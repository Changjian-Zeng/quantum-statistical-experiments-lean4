import QuantumCommon.TaskPower
import QuantumCommon.RiskRecord

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

/-- The statement explicitly orders the two minima, so subtraction never truncates. -/
def recordGap (big small : ℕ → Prop) (c : ℕ) : Prop :=
  ∃ a b : ℕ, IsLeast {n | big n} a ∧ IsLeast {n | small n} b ∧
    a ≤ b ∧ b ≤ a + c

theorem record_minimum {big small : ℕ → Prop} {c : ℕ}
    (h : ∃ n, big n) (hg : ∀ n, small n → big n)
    (hl : ∀ n, big n → small (n+c)) : recordGap big small c := by
  classical
  have h' : ∃ n, small n := ⟨_,hl _ (Nat.find_spec h)⟩
  exact ⟨Nat.find h, Nat.find h',
    ⟨Nat.find_spec h,fun _ hn => Nat.find_min' h hn⟩,
    ⟨Nat.find_spec h',fun _ hn => Nat.find_min' h' hn⟩,
    Nat.find_min' h (hg _ (Nat.find_spec h')),
    Nat.find_min' h' (hl _ (Nat.find_spec h))⟩

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

theorem task_minimum (hp : IsQuantumState P) {η : ℝ} (hc : copyComparison P Q η)
    (hd : 2 ≤ d) {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)]
    {X Y : (t : T) → Z t → ℝ} (h : ∃ n, taskCopies P Q d X Y n) :
    recordGap (taskCopies P Q d X Y) (taskCopies P Q 2 X Y) (extraCopies d η) := by
  have hd' : 0 < d := by omega
  refine record_minimum h (fun _ => risk_copies_mono hd) ?_
  intro n hn
  have : ∀ t, Nonempty (Z t) := task_nonempty (tensorPowerMat_isQuantumState hp n) hd' hn
  exact hc d hd' T Z X Y n hn

theorem task_gap (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hx : ∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0) (hy : ∃ v, P *ᵥ v = 0 ∧ Q *ᵥ v ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      (∃ n, taskCopies P Q d X Y n) →
      recordGap (taskCopies P Q d X Y) (taskCopies P Q 2 X Y) (extraCopies d η) := by
  obtain ⟨η,hη,hη',hc⟩ := task_power hp hq hx hy
  exact ⟨η,hη,hη',fun _ hd _ _ _ _ _ h => task_minimum hp hc hd h⟩

end QuantumCommon
