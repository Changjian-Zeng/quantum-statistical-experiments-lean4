import QuantumCommon.FcPowFiniteBound
import QuantumCommon.FcLimit

/-! Lower bounds for the threshold, valid without assuming attained equality. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

open Filter Topology

theorem fcLimit_from_linear (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t) {a b w : ℝ}
    (h : ∀ n : ℕ, n*a - n*b ≤ w * fcBlockCost X Y J n) :
    a - b ≤ w * fcLimit X Y J := by
  apply ge_of_tendsto ((fcLimit_spec hx hy hf).1.const_mul w)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := h n
  rw [← mul_sub,mul_comm (n:ℝ)] at hl
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr hl

theorem fcLimit_root_lower (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (hf : ∃ t, FcAt X Y J t) :
    log (commonRoot (X 0) (X 1)) - log (commonRoot (Y 0) (Y 1)) ≤ fcLimit X Y J := by
  rw [← one_mul (fcLimit X Y J)]
  apply fcLimit_from_linear hx hy hf
  intro n
  rw [one_mul]
  exact fcCost_root_lower hx hy hs (fcBlock_finite hx hy hf n)

theorem fcLimit_profile_lower (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (hf : ∃ t, FcAt X Y J t) {s : ℝ} (hu : s ∈ Set.Icc (0:ℝ) 1) :
    log (commonProfile (X 0) (X 1) s) - log (commonProfile (Y 0) (Y 1) s) ≤
      fcWeight J s * fcLimit X Y J :=
  fcLimit_from_linear hx hy hf fun n =>
    fcCost_profile_lower hx hy hs (fcBlock_finite hx hy hf n) hu

end QuantumCommon
