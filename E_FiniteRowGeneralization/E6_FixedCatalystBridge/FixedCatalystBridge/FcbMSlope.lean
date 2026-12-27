import JointReversible
import CriticalBlockStructure
import FcbMGain

namespace FixedCatalystBridge
open Matrix BlockDiagMemory CriticalBlockStructure
open QuantumCommon hiding copies
open LieMemory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {h d f b p q e n m k l : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {Z : Fin h → Space k} {T : Fin h → Space l} {A : Fin h → Space b} {a : Fin h}

theorem separating_schedule (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (a : Fin h) (hp : 0 < p) (hq : 0 < q)
    (F : Exact (copies X q) (copies Y p)) (R : Exact (copies Y p) (copies X q)) :
    ∃ (P : LineData d) (Q : LineData f), PairedPulse X Y a P Q ∧
      0 < logOffset (lineShift (X a) P) ∧ 0 < logOffset (lineShift (Y a) Q) ∧
      (p:ℝ)*logOffset (lineShift (Y a) Q) = (q:ℝ)*logOffset (lineShift (X a) P) := by
  obtain ⟨_,fc⟩ := cross_plain F
  obtain ⟨_,rc⟩ := cross_plain R
  have z : Exact (copies X 1) (copies Y 0) := exact_empty X Y (fun i => (hx i).2) 1
  obtain ⟨_,zc⟩ := cross_plain z
  by_contra hn
  have hi : PulseAgreement X Y a 1 ((d:ℝ)+1) := by
    intro P Q H
    have pp := H.paired
    have eq := le_antisymm (cross_log hx hy fc pp) (cross_log hy hx rc pp.symm)
    have nn : 0 ≤ logOffset (lineShift (X a) P) := by simpa using cross_log hx hy zc pp
    have hp' : 0 < (p:ℝ) := by positivity
    have hq' : 0 < (q:ℝ) := by positivity
    rcases nn.eq_or_lt with he|hs
    · have ey : logOffset (lineShift (Y a) Q) = 0 :=
        (mul_eq_zero.mp (eq.trans (by rw [← he,mul_zero]))).resolve_left hp'.ne'
      rw [ey,mul_zero,← he]
    have ht : 0 < (p:ℝ)*logOffset (lineShift (Y a) Q) := eq.symm ▸ mul_pos hq' hs
    exact (hn ⟨P,Q,pp,hs,pos_of_mul_pos_right ht hp'.le,eq⟩).elim
  obtain ⟨_,_,_,hv,_,hu,_,he,_⟩ := hi.blocks hx hy diff zero_lt_one
  exact exchange_impossible hv hu he

def CrossBound (X : Fin h → Space d) (Y : Fin h → Space f) (p q : ℕ) : Prop :=
  ∀ {aux : Bool} {n m j : ℕ}, Cross aux X Y n m j → q*m ≤ p*n

theorem reversible_bound (hz : ∀ i, IsFaithfulState (Z i))
    (ht : ∀ i, IsFaithfulState (T i)) (zx : Exact Z X) (xz : Exact X Z)
    (ty : Exact T Y) (yt : Exact Y T) (diff : ∃ i j, X i ≠ X j) (a : Fin h)
    (hp : 0 < p) (hq : 0 < q)
    (F : Exact (copies Z q) (copies T p)) (R : Exact (copies T p) (copies Z q)) :
    CrossBound X Y p q ∧ CrossBound Y X q p := by
  have diff' : ∃ i j, Z i ≠ Z j := by
    obtain ⟨i,j,hij⟩ := diff
    obtain ⟨Φ,hΦ⟩ := zx
    exact ⟨i,j,fun h => hij (by rw [← hΦ,← hΦ,h])⟩
  obtain ⟨_,_,w,hx,hy,eq⟩ := separating_schedule hz ht diff' a hp hq F R
  exact ⟨fun H => ratio_bound hx eq (cross_log hz ht (cross_transfer zx yt H) w),
    fun H => ratio_bound hy eq.symm (cross_log ht hz (cross_transfer ty xz H) w.symm)⟩

theorem reversible_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : 0 < p) (hq : 0 < q) (F : Exact (copies X q) (copies Y p))
    (B : CrossBound X Y p q) :
    CatalystCenterPetz.asymptoticRateOf (plainBlocks X Y) = ENNReal.ofReal ((p:ℝ)/q) := by
  apply peak_rate (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))
  refine ⟨hq,hp,F,fun n m H => ?_⟩
  have H' : Exact (copies X n) (copies Y m) := H
  obtain ⟨_,hc⟩ := cross_plain H'
  exact B hc

theorem reversible_iff (ha : Admissible A) (B : CrossBound X Y p q)
    (F : ∀ n m, q*m ≤ p*n → fixedBlocks X Y A n m) (n m : ℕ) :
    fixedBlocks X Y A n m ↔ q*m ≤ p*n := by
  refine ⟨fun H => ?_,F n m⟩
  obtain ⟨_,hw⟩ := cross_return (X := X) (Y := Y) (n := n) (m := m) ha H
  exact B hw

end FixedCatalystBridge
