import QuantumSpectral.Power
import QuantumSpectral.Growth
import QuantumSpectral.MomentBound
import QuantumSpectral.LogForm

namespace QuantumSpectral
open Set Filter
variable {I : Type} [Fintype I]

private theorem moment_nn (x y : I → ℝ) (t : ℝ) : 0 ≤ moment x y t := by
  exact Finset.sum_nonneg fun i _ => by unfold atomValue; split <;> positivity

private theorem smaller (d u r v t z : ℝ) (hd : d < u) (hr : r < v) (ht : t ∈ Icc (0:ℝ) 1)
    (h : Real.exp (t*u + (1-t)*v) * z ≤ 1) :
    Real.exp (t*d + (1-t)*r) * z < 1 := by
  by_cases hz : 0 < z
  · have gap : t*d + (1-t)*r < t*u + (1-t)*v := by
      rcases ht.1.eq_or_lt with eq|pos
      · rw [← eq]; simpa
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd pos)
          (mul_le_mul_of_nonneg_left hr.le (sub_nonneg.mpr ht.2))
    exact (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr gap) hz).trans_le h
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_gt hz)).trans_lt zero_lt_one

theorem curve_iff (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (o : Bool) (d r : ℝ) :
    (∃ u > d, ∃ v > r, Occ o (fun n => curve x y u v n ≤ 1)) ↔
      ∃ t ∈ Ioo (0:ℝ) 1, Real.exp (t*d+(1-t)*r) * moment x y t < 1 := by
  have px (u : ℝ) (i : I) := mul_nonneg (Real.exp_pos u).le (hx i)
  have py (v : ℝ) (i : I) := mul_nonneg (Real.exp_pos v).le (hy i)
  constructor
  · rintro ⟨u,hu,v,hv,k⟩
    have low : ∃ᶠ n in atTop, curve x y u v n ≤ 1 := by
      cases o
      · exact Filter.Eventually.frequently k
      · exact k
    simp_rw [mass_scaled] at low
    obtain ⟨t,ht,b⟩ := bounded_moment _ _ (px u) (py v) low
    rw [moment_scaled] at b
    have e := smaller _ _ _ _ _ _ hu hv ht b
    rw [← moment_scaled] at e
    obtain ⟨s,hs,h⟩ := interior _ _ ⟨t,ht,e⟩
    rw [moment_scaled] at h
    exact ⟨s,hs,h⟩
  · rintro ⟨t,ht,small⟩
    obtain ⟨u,du,v,rv,h⟩ := perturb _ _ _ _ small
    rw [← moment_scaled] at h
    have all (n : ℕ) : curve x y u v n ≤ 1 := by
      rw [mass_scaled]
      exact (moment_bound _ _ (px u) (py v) t ⟨ht.1.le,ht.2.le⟩ n).trans
        (pow_le_one₀ (moment_nn _ _ _) h.le)
    refine ⟨u,du,v,rv,?_⟩
    cases o
    · exact Filter.Eventually.of_forall all
    · exact (Filter.Eventually.of_forall all).frequently

open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem variational {m : ℕ} {A B : Mat (Fin m)} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (E : Blocks A) (F : Blocks B) (o : Bool) (r : ℝ) :
    pairRate (matTensorPow A) (matTensorPow B) o r =
      ⨆ t : ℝ, ⨆ (_ : t ∈ Ioo (0:ℝ) 1), valueAt r t (moment (leftMass E F) (rightMass E F) t) := by
  apply cuts_equal
  intro d
  rw [pair_lt, spectral_iff o d r (iid_positive ha) (iid_positive hb) (powers E) (powers F)]
  simp only [Spectral, total_powers, lt_iSup_iff, exists_prop]
  refine (curve_iff (leftMass E F) (rightMass E F)
    (fun i => mul_nonneg (E.nn _) (weight_nn _ _ i))
    (fun i => mul_nonneg (F.nn _) (weight_nn _ _ i)) o d r).trans ?_
  apply exists_congr
  intro t
  exact and_congr_right fun ht => (valueAt_iff _ _ _ _ ht.1).symm

end QuantumSpectral
