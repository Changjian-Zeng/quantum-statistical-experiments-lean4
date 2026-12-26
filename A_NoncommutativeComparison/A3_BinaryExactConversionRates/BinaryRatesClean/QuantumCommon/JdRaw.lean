import QuantumCommon.JdSelect
import QuantumCommon.JdRoute
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker MatrixOrder
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- Data before the private contraction. No post-screen operator
inequality, tensor angle estimate or failure extension is assumed. -/
def JdRaw (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N k b : ℕ) (ρ K c : ℝ) : Prop :=
  ∃ (H O E F : Type) (_ : Fintype H) (_ : Fintype O) (_ : Fintype E) (_ : Fintype F)
    (_ : DecidableEq H) (_ : DecidableEq O) (_ : DecidableEq F)
    (δ : Fin 2 → Type) (_ : ∀ i, Fintype (δ i)) (_ : ∀ i, DecidableEq (δ i))
    (A : (i : Fin 2) → Matrix H (δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (J : (i : Fin 2) → Matrix (δ i) F ℂ) (B : Fin 2 → Sq O)
    (L : E → Matrix O (Σ i, Fin k → δ i) ℂ),
    (∀ i, IsQuantumState (X i)) ∧ (∀ i, IsQuantumState (B i)) ∧
    Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ) ∧ Exact B (fcBlock Y b) ∧
    (∀ i, (A i)ᴴ * A i = 1) ∧ (∀ i, (J i)ᴴ * J i = 1) ∧
    (∀ i j, A i * J i = A j * J j) ∧
    (∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y) ∧
    (∀ i, JdWeight (X i) (J i * (J i)ᴴ) (K^2)) ∧
    (∀ i, (∑ e, columns (L e) i * tensorPowerMat (X i) k *
      (columns (L e) i)ᴴ) ≤ c • B i) ∧
    let V := columns (winPsiStack L)
    let W := fun i => jdGramTensor (J i) k
    (∀ i, (1 - (V i)ᴴ * V i).PosSemidef) ∧
    (∀ i, (V i * W i)ᴴ * (V i * W i) = 1) ∧
    ∀ i j, V i * W i = V j * W j

theorem jdRaw_compressed {N k b d l : ℕ} {ρ K c : ℝ}
    (hρ : 0 ≤ ρ) (ht : ρ < 1) (hK : 1 ≤ K)
    (hk : 0 < k) (hl : k ≤ 4^l) (hd : (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ))
    (h : JdRaw Z Y N k b ρ K c) :
    JdCompressed Z Y (jdGramRays ((1+ρ)/2)) (k*N) b ((9*(K+1))^(2*d*2^l)*c) := by
  obtain ⟨H,O,E,F,_,_,_,_,_,_,_,δ,_,_,A,X,J,B,L,hX,hB,hpre,hpost,hD,hj,hu,
    hc,hw,hcost,hv,he,hs⟩ := h
  exact jdSelect A X J L hX hB hpre hpost hD hj hu hρ ht hc hK hw hk hl hd hcost hv he hs

end QuantumCommon
