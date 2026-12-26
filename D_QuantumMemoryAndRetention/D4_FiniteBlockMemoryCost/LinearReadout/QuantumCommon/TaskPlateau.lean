import QuantumCommon.RiskDimension
import QuantumCommon.TaskChannel
import QuantumCommon.TaskVariable

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}
    {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)] {X Y : (t : T) → Z t → ℝ}

/-- A label-dependent dimension bound and a uniform register give the same tasks. -/
theorem task_models [∀ t, Nonempty (Z t)] [∀ t, DecidableEq (Z t)]
    (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    variableRecord P Q d X Y ↔ channelRecord P Q d X Y :=
  variable_iff.trans (channel_iff hp hq).symm

theorem task_between {c : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : recordGap (cpCopies P Q d X Y) (cpCopies P Q 2 X Y) c) :
    recordGap (cpCopies P Q d X Y) (cpCopies P Q k X Y) c := by
  classical
  obtain ⟨a,b,ha,hb,_,hgap⟩ := h
  have hh : ∃ n, cpCopies P Q k X Y n := ⟨b,cp_copies_mono (by norm_num) hk hb.1⟩
  refine ⟨a,Nat.find hh,ha,⟨Nat.find_spec hh,fun _ hx => Nat.find_min' hh hx⟩,?_,?_⟩
  · exact ha.2 (cp_copies_mono (by omega) hd (Nat.find_spec hh))
  · exact le_trans (Nat.find_min' hh (cp_copies_mono (by norm_num) hk hb.1)) hgap

/-- In particular d can be the successor of k. -/
theorem task_plateau (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k d : ℕ, 2 ≤ k → k ≤ d →
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      (∃ n, cpCopies P Q d X Y n) →
      recordGap (cpCopies P Q d X Y) (cpCopies P Q k X Y) (extraCopies d η) := by
  obtain ⟨η,hη,hη',h⟩ := cp_task_gap hp hq hPQ hQP
  refine ⟨η,hη,hη',?_⟩
  intro k d hk hd T Z inst X Y ha
  exact task_between hk hd (h d (hk.trans hd) T Z X Y ha)

end QuantumCommon
