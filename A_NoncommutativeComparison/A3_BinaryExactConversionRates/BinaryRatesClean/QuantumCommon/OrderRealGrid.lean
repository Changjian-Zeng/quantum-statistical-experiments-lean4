import QuantumCommon.OrderRates
import QuantumCommon.OrderSourceReal

/-! A floor with a nonzero fractional part is a strictly smaller
block ratio. Exact hits of the integer grid require a separate test. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {t r : ℝ}

theorem grid_off_line (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (h : x ≤ commonRoot A (tiltRow B t)^r)
    (hn : 0 < n) (hm : 0 < m) (hij : (m:ℝ) < r*n) :
    ∃ k : ℕ, 0 < k ∧ plainBlocks (crossPair x y) (binaryRows A B) (k*n) (k*m) := by
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hy' : y ∈ Set.Ioc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
  apply ((eventually_gt_atTop 0).and (cross_to_eventually hx' hy' ha hb hm ?_)).exists
  intro s hs
  exact edge_strict_power (edge_interior hx hy hs)
    ⟨profile_nn ha.1 hb.1 _ hs,profile_le_one ha hb hs⟩ hr
      ((real_test_le hx' hy' ha hb hr he).mp h s hs) hn hij

theorem grid_match (hx : 0 < x) (hn : 0 < n) (h : (m:ℝ)=r*n)
    (he : log (x/y) = r*t) {z : ℝ} (hz : 0 ≤ z) :
    (n:ℝ)*log (x/y)=m*t ∧ (x < z^r → x^n < z^m) ∧
      (x = z^r → x^n = z^m) := by
  have eq : (z^r)^n = z^m := by
    rw [← Real.rpow_mul_natCast hz,← h,Real.rpow_natCast]
  refine ⟨by rw [he,h,mul_comm r (n:ℝ),mul_assoc],?_,?_⟩
  · intro h'
    rw [← eq]
    exact pow_lt_pow_left₀ h' hx.le hn.ne'
  · intro e
    rw [e,eq]

theorem grid_necessary (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t)
    (h : EventuallyFloor (overlapBlocks (crossPair x y) (binaryRows A B)) r) :
    let R := commonRoot A (tiltRow B t)
    x ≤ R^r ∧ (x = R^r → ∀ n m : ℕ, 0 < n → (m:ℝ)=r*n →
      R ∈ commonTraces A (tiltRow B t)) := by
  intro R
  refine ⟨real_floor_necessary hx hy ha hb hr he (overlap_tests hx hy ha hb) h,?_⟩
  intro e n m hn hnm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by rw [hnm]; exact mul_pos hr hn'
  have hm : 0 < m := by exact_mod_cast hm'
  obtain ⟨he',_,heq⟩ := grid_match hx.1 hn hnm he (psd_root_nn ha.1 (tiltRow_psd hb.1 t))
  have rat : (m:ℝ)/n=r := (div_eq_iff hn'.ne').mpr hnm
  rw [← rat] at h
  rcases (overlap_rational_rate hx hy ha hb hn hm he').2.2.2.mpr h with hlt|⟨_,hw⟩
  · exact False.elim (hlt.ne (heq e))
  exact hw

end QuantumCommon
