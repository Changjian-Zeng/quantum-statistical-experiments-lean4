import PairTest
import TracePair
import PoweredTop
import CoarseLog

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

theorem pair_to_peak (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (p : PairTest v g M) : CommonPeak v g M := by
  intro X Y hx hy u hu
  let q := ∑ i, v i
  have hq : 0 < q := r.degree
  have pp (i : I) (Z : Packet L) : 0 ≤ topValue (M i) q Z :=
    top_nonneg (fun D => ((m i).pos D).posSemidef) hq Z
  obtain ⟨i,hi⟩ := remove_dimension
    (rpow_nonneg (sym_nonneg r X) q) (rpow_nonneg (sym_nonneg r Y) q)
    (fun i => pp i X) (fun i => pp i Y) (Fintype.card X.D + Fintype.card Y.D)
    (fun n _ => by
      obtain ⟨j,a⟩ := p _ _ (sym_inhabited X n) (sym_inhabited Y n)
      have b := trace_pair r (m j) _ _ a
      rw [raised_radius r X,raised_radius r Y,raised_top (m j) hq,raised_top (m j) hq] at b
      refine ⟨j,b.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
      · exact mul_le_mul_of_nonneg_left (type_product X Y n) two_pos.le
      · exact mul_nonneg (pow_nonneg (rpow_nonneg (sym_nonneg r Y) q) _)
          (pow_nonneg (pp j X) _))
    _ (one_lt_rpow hu hq)
  have pos (W : Packet L) := ((m i).pos W).posSemidef
  rw [top_power pos hq,top_power pos hq] at hi
  exact ⟨i,unpower (sym_nonneg r X) (top_nonneg pos one_pos Y)
    (sym_nonneg r Y) (top_nonneg pos one_pos X) (one_pos.trans hu) hq hi⟩

theorem finite_to_pair (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (f : FiniteTest v g M) : PairTest v g M := by
  intro X Y hx hy
  let W : Bool → Packet L := fun j => if j then X else Y
  have n (j : Bool) : Nonempty (W j).D := by cases j; exact hy; exact hx
  obtain ⟨i,h⟩ := f Bool W n _ (half_pos (log_pos (show (1:ℝ) < 2 by norm_num)))
  exact ⟨i,coarse_log (r.pos X hx) (r.pos Y hy) (full_positive (m i) X r.degree)
    (full_positive (m i) Y r.degree) (h true) (h false)⟩

theorem peak_iff_finite (r : Ordinary v g) (m : ∀ i, Compatible (M i)) :
    CommonPeak v g M ↔ FiniteTest v g M := by
  constructor
  · intro h J _ W n _ e
    exact simultaneous r m h W n e
  · exact fun h => pair_to_peak r m (finite_to_pair r m h)

theorem peak_iff_pair (r : Ordinary v g) (m : ∀ i, Compatible (M i)) :
    CommonPeak v g M ↔ PairTest v g M :=
  ⟨fun h => finite_to_pair r m ((peak_iff_finite r m).mp h), pair_to_peak r m⟩

end ExteriorPowers
#print axioms ExteriorPowers.pair_to_peak
#print axioms ExteriorPowers.finite_to_pair
#print axioms ExteriorPowers.peak_iff_finite
#print axioms ExteriorPowers.peak_iff_pair
