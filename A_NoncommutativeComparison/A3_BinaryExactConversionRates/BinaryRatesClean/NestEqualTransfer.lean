import FaithfulPair
import MixedTargets
import QuantumCommon.MeanDualRebase

noncomputable section
namespace NestEqual
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ρ σ : Sq I} {B A : Sq J}

theorem mix_exact (h : Exact (binaryRows ρ σ) (binaryRows B A)) (d : ℝ) :
    Exact (mixedTarget ρ σ d) (mixedTarget B A d) := by
  obtain ⟨Φ,g⟩ := h
  have x : Φ.apply ρ = B := g 0
  have y : Φ.apply σ = A := g 1
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · change Φ.apply (firstMix ρ σ d) = firstMix B A d
    rw [firstMix,firstMix,Φ.apply_add,← Complex.coe_smul,← Complex.coe_smul,
      Φ.apply_smul,Φ.apply_smul,Complex.coe_smul,Complex.coe_smul,x,y]
  · exact y

theorem transfer
    (f : ∀ {D : Type} [Fintype D] [DecidableEq D] {C T : Sq D},
      IsQuantumState C → IsQuantumState T → C.PosDef → T.PosDef → C ≠ T →
      ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0,
        plainBlocks (mixedTarget C T d) (binaryRows C T) (c+m) m)
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (eq : LinearMap.range σ.mulVecLin = LinearMap.range ρ.mulVecLin) (ne : ρ ≠ σ) :
    ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0,
      plainBlocks (mixedTarget ρ σ d) (binaryRows ρ σ) (c+m) m := by
  have v (i : Fin 2) : IsQuantumState (binaryRows ρ σ i) := by
    fin_cases i
    · exact hr
    · exact hs
  obtain ⟨X,u,l,r⟩ := AnchorLift.faithful_pair v eq.symm
  have e : X.val = binaryRows (X.val 0) (X.val 1) := by
    funext i
    fin_cases i <;> rfl
  rw [e] at l r
  have n : X.val 0 ≠ X.val 1 := by
    intro t
    obtain ⟨Ψ,g⟩ := r
    apply ne
    exact (show Ψ.apply (X.val 0) = ρ from g 0).symm.trans ((congrArg Ψ.apply t).trans (g 1))
  obtain ⟨c,hc,k⟩ := f (u 0) (u 1) (X.hp 0) (X.hp 1) n
  exact ⟨c,hc,fun m => (k m).mono fun d hd => mean_plain_transport (mix_exact l d) hd r⟩

end NestEqual
#print axioms NestEqual.mix_exact
#print axioms NestEqual.transfer
