import QuantumCommon.Sufficient
import QuantumCommon.Join
import QuantumCommon.FlagRepair
import QuantumCommon.BinaryPTP
import QuantumCommon.Matched
import QuantumCommon.Reuse

noncomputable section
namespace NestCompact
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
set_option maxHeartbeats 1700000
open scoped MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B H K : Sq I} {a d : ℝ}

def signalLaw (a : ℝ) (i t : Fin 2) := if i = t then 1-a else a

def signal (a : ℝ) (i : Fin 2) := diagLaw (signalLaw a i)

theorem signal_positive (l : 0 < a) (u : a < 1/2) (i t : Fin 2) :
    0 < signalLaw a i t := by
  unfold signalLaw
  split <;> linarith

theorem signal_state (l : 0 < a) (u : a < 1/2) (i : Fin 2) : IsQuantumState (signal a i) := by
  apply diagonal_state _ (fun t => (signal_positive l u i t).le)
  fin_cases i <;> simp [Fin.sum_univ_two,signalLaw]

theorem signal_full (l : 0 < a) (u : a < 1/2) (i : Fin 2) :
    LinearMap.range (signal a i).mulVecLin = ⊤ := by
  have h : (signal a i).PosDef := PosDef.diagonal fun t =>
    Complex.pos_iff.mpr ⟨signal_positive l u i t,rfl⟩
  exact LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr h.isUnit)

theorem signal_supply {Z : Fin 2 → Sq I} (hz : ∀ i, IsQuantumState (Z i)) (ne : Z 0 ≠ Z 1)
    (l : 0 < a) (u : a < 1/2) : Prepared Z (signal a) := by
  apply prepare_of_tests hz (signal_state l u)
  refine ⟨?_,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  · intro i j _
    rw [signal_full l u j]
    exact le_top
  · intro S T _
    let v : Fin 2 → ℂ := Pi.single 0 1
    have h (R : Set (Fin 2)) : InCommon (signal a) R v := by
      intro i _
      rw [signal_full l u i]
      exact Submodule.mem_top
    exact ⟨v,v,h S,h T,by simp [v]⟩

variable {m c : ℕ} {G : Type} [Fintype G] [DecidableEq G]

theorem signal_control (Φ Ψ : CPTPMap I G) (B A : Sq I) (U V : Sq G)
    (p : (1-a) • Φ.apply B + a • Ψ.apply B = U)
    (q : a • Φ.apply A + (1-a) • Ψ.apply A = V) :
    Exact (fun i => binaryRows B A i ⊗ₖ signal a i) (binaryRows U V) := by
  obtain ⟨T,h⟩ := controlled_channel ![Φ,Ψ]
  refine ⟨T,fun i => ?_⟩
  dsimp only
  rw [signal,h,Fin.sum_univ_two]
  simp only [Complex.coe_smul]
  fin_cases i
  · simpa [binaryRows,signalLaw] using p
  · simpa [binaryRows,signalLaw] using q

theorem signal_split (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G)
    (p : Exact (fun i => tensorPowerMat (Z i) c) (signal a))
    (q : Exact (fun i => tensorPowerMat (Z i) m ⊗ₖ signal a i)
      (fun i => tensorPowerMat (Y i) m)) :
    plainBlocks Z Y (c+m) m := by
  rw [Nat.add_comm]
  obtain ⟨Φ,f⟩ := exact_trans
    (exact_kron (exact_id (fun i => tensorPowerMat (Z i) m)) p) q
  refine ⟨relabel (splitWord I m c) (Equiv.refl _) Φ,fun i => ?_⟩
  dsimp only
  rw [tensor_split,relabel_apply]
  exact f i

end NestCompact
#print axioms NestCompact.signalLaw
#print axioms NestCompact.signal
#print axioms NestCompact.signal_positive
#print axioms NestCompact.signal_state
#print axioms NestCompact.signal_full
#print axioms NestCompact.signal_supply
#print axioms NestCompact.signal_control
#print axioms NestCompact.signal_split