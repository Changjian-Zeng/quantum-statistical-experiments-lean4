import CommonCutoff
import FoldedBoth
import SpectralCells

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory ZeroInterDuality Real
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d : ℕ}
    {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i))

theorem harmonic_comparison {a b x y s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ x) (hy : b ≤ y) (hs : 0 < s) (hr : s < 1) :
    harmonic a b ≤ x^s * y^(1-s) := by
  have m : harmonic a b ≤ min a b := by
    rw [harmonic,le_min_iff]
    constructor <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith
  have h := lt_min ha hb
  apply m.trans
  calc
    _ = min a b ^ s * min a b ^ (1-s) := by
      rw [← Real.rpow_add h,show s+(1-s)=1 by ring,Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h.le ((min_le_left _ _).trans hx) hs.le)
      (Real.rpow_le_rpow h.le ((min_le_right _ _).trans hy) (sub_nonneg.mpr hr.le))
      (Real.rpow_nonneg h.le _) (Real.rpow_nonneg (ha.le.trans hx) _)

omit [Fintype I] [LinearOrder I] in
theorem first_table (i j : I) {s : ℝ} (hs : 0 < s) (hr : s < 1) :
    firstPower (X i) (X j) s =
      ∑ a, ∑ b, (hx i).1.isHermitian.eigenvalues a ^ s *
        (hx j).1.isHermitian.eigenvalues b ^ (1-s) *
        ‖((rowBasis hx i)ᴴ * rowBasis hx j) a b‖^2 := by
  have form (k : I) (u : ℝ) (hu : 0 < u) :
      matPosRpow (X k) u = rowBasis hx k *
        diagonal (fun a => (((hx k).1.isHermitian.eigenvalues a ^ u : ℝ) : ℂ)) *
        (rowBasis hx k)ᴴ := by
    rw [matPosRpow,dite_eq_left (hx k).1.isHermitian]
    dsimp only [rowBasis]
    congr 3
    funext a
    split
    · rfl
    next h =>
      rw [le_antisymm (not_lt.mp h) ((hx k).1.eigenvalues_nonneg a),Real.zero_rpow hu.ne']
  rw [firstPower,form _ _ hs,form _ _ (sub_pos.mpr hr)]
  exact frame_trace _ _ _ _

theorem above_sum_le {J : Type} [Fintype J] (P : J → Prop) [DecidablePred P]
    (f : J → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a : Subtype P, f a.val) ≤ ∑ a, f a := by
  rw [subset_sum P f]
  apply Finset.sum_le_sum
  intro a _
  split
  · exact le_rfl
  exact hf _

end MultipleDecisions
