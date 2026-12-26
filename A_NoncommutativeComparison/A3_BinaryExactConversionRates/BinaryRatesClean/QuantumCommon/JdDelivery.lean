import QuantumCommon.JdCount
import QuantumCommon.JdAct
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}


def JdRead (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (R : Fin 2 → Sq U) : Prop :=
  ∃ p : Fin 2 → ℝ, Exact Z
    (fun j => fromBlocks ((p j : ℂ) • Y j) 0 0 (((1-p j : ℝ) : ℂ) • R j))

theorem jdDelivery (hz : ∀ j, IsQuantumState (Z j))
    (hy : ∀ j, IsQuantumState (Y j)) (hr : ∀ j, IsQuantumState (R j))
    (hs : JdRead Z Y R) (hb : JdGoal Z R Y P M P) (ht : JdTree P M n i u) :
    JdGoal Z R Y n i u := by
  obtain ⟨p,hp⟩ := hs
  induction ht with
  | empty => exact jdGoal_zero hz hr
  | exchange hn _ ih => exact jdFull hy hb hn ih
  | read _ _ _ ih ig =>
    exact exact_trans (jdLeft _ _ _ _) (jdAct hp (jdKeep ih)
      (exact_trans (jdCollect _ _ _ _) ig))

theorem jdPlain {a b : ℕ} (hz : ∀ j, IsQuantumState (Z j))
    (hy : ∀ j, IsQuantumState (Y j)) (hr : ∀ j, IsQuantumState (R j))
    (hs : JdRead (fcBlock Z a) (fcBlock Y b) R)
    (hb : JdGoal (fcBlock Z a) R (fcBlock Y b) P M P)
    (hp : 0 < P) (h : ℕ) :
    plainBlocks Z Y ((h*(P+M)+P-1)*a) (h*P*b) := by
  apply jdFlatten (R := R)
  apply jdDelivery (fcBlock_state hz a) (fcBlock_state hy b) hr hs hb
  apply jdCount hp (Nat.zero_le _) (h := h) le_rfl
  rw [Nat.mul_add]
  omega

theorem jdSlope {a b : ℕ} {r : ℝ} (ha : 0 < a) (hp : 0 < P) (hr : 0 ≤ r)
    (hg : r*((P:ℝ)+M)*a < P*(b:ℝ)) :
    ∃ h : ℕ, 0 < (h*(P+M)+P-1)*a ∧
      r < (↑(h*P*b) : ℝ) / ↑((h*(P+M)+P-1)*a) := by
  have he := sub_pos.mpr hg
  obtain ⟨j,hj⟩ := exists_nat_gt (r * P * a / (P*(b:ℝ)-r*(P+M)*a))
  let h := j+1
  have hh : 0 < h := Nat.succ_pos _
  have h₁ : 0 < h*(P+M)+P-1 := by
    have := Nat.mul_pos hh (show 0 < P+M by omega)
    omega
  refine ⟨h,Nat.mul_pos h₁ ha,?_⟩
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos h₁ ha)),Nat.cast_mul]
  have ht : r * P * a < (h:ℝ) * (P*b-r*(P+M)*a) :=
    (div_lt_iff₀ he).mp (hj.trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
  have hl : (↑(h*(P+M)+P-1) : ℝ) ≤ ↑(h*(P+M)+P) := Nat.cast_le.mpr (by omega)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) hr) ?_
  push_cast
  linarith only [ht]

theorem jdRate {a b : ℕ} {r : ℝ} (hz : ∀ j, IsQuantumState (Z j))
    (hy : ∀ j, IsQuantumState (Y j)) (hr : ∀ j, IsQuantumState (R j))
    (hs : JdRead (fcBlock Z a) (fcBlock Y b) R)
    (hb : JdGoal (fcBlock Z a) R (fcBlock Y b) P M P)
    (ha : 0 < a) (hp : 0 < P) (hr' : 0 ≤ r)
    (hg : r*((P:ℝ)+M)*a < P*(b:ℝ)) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨h,hp',hg'⟩ := jdSlope ha hp hr' hg
  exact eventual_of_better_block (plain_stable Z Y (fun j => (hz j).2) (fun j => (hy j).2))
    hp' (jdPlain hz hy hr hs hb hp h) hr' hg'

end QuantumCommon
