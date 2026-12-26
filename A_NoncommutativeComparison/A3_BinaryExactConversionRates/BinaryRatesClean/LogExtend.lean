import KernelTests

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments MeasureTheory Filter

variable {D : Type} [Fintype D]

theorem log_extend {B : (D → ℂ) → ℝ} (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (a : Invariant B) :
    ∃ g, Continuous g ∧ Invariant g ∧
      ∀ z, star z ⬝ᵥ z = 1 → g z = Real.log (B z) := by
  let F := fun z : D → ℂ => max (B z) ‖star z ⬝ᵥ z - 1‖
  have c : Continuous F :=
    b.max ((continuous_id.star.dotProduct continuous_id).sub continuous_const).norm
  have q (z) : 0 < F z := by
    by_cases hz : star z ⬝ᵥ z = 1
    · exact (p z hz).trans_le (le_max_left _ _)
    · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hz)).trans_le (le_max_right _ _)
  have e (z) (hz : star z ⬝ᵥ z = 1) : F z = B z := by
    unfold F
    rw [hz, sub_self, norm_zero, max_eq_left (p z hz).le]
  refine ⟨fun z => Real.log (F z), c.log (fun z => (q z).ne'), ?_, ?_⟩
  · intro x u r hr
    have w : star (r • x) ⬝ᵥ (r • x) = 1 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, u, smul_eq_mul, mul_one,
        Complex.star_def, Complex.conj_mul', hr, Complex.ofReal_one, one_pow]
    dsimp only
    rw [e _ w, e _ u, a x u r hr]
  · intro z hz
    exact congrArg Real.log (e z hz)

theorem shift_congr [DecidableEq D] {g h : (D → ℂ) → ℝ}
    (e : ∀ z, star z ⬝ᵥ z = 1 → g z = h z) (a : ShiftTest g) : ShiftTest h := by
  apply a.mono
  intro n hn x y q
  have eq : shiftAt g x y n = shiftAt h x y n := by
    unfold shiftAt
    congr 1
    apply integral_congr_ae
    filter_upwards [directions_unit D] with z hz
    rw [e z hz]
  rw [← eq]
  exact hn x y q

end SphereCalculus

#print axioms SphereCalculus.log_extend
#print axioms SphereCalculus.shift_congr
