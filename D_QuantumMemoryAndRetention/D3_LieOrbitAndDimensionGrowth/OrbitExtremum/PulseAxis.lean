import LineFamilies

noncomputable section
namespace LieMemory
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

theorem site_integral {h d : ℕ} (X : Fin h → Space d) (a j : Fin h)
    (B C : ℝ → Space d) (b : ℝ → ℝ)
    (hc : ∀ᵐ u : ℝ, b u = 0 ∨ C u = (B u)ᴴ) :
    (∫ u, rightDensity u •
      (C u * (b u • siteVector X a j (fun _ => 1) u) * (C u)ᴴ)) =
      ∫ u, b u • (rightDensity u • siteVector X a j B u) := by
  apply integral_congr_ae
  filter_upwards [hc] with u hu
  rcases hu with hz | he
  · simp [hz]
  · rw [he,conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,smul_comm]
    simp only [siteVector,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem pulse_axis {p d : ℕ} (H : Space d) (F : ℝ × Coordinates p → Space d)
    (hf : ∀ z, AnalyticAt ℝ F z) :
    let L := fun v => H + F (1,v)
    ContDiffAt ℝ 1 L 0 ∧
      ∀ i : Fin p, HasDerivWithinAt (fun s : ℝ => L (s • (Pi.single i 1 : Coordinates p)))
        (fderiv ℝ F (1,0) (0,Pi.single i 1)) (Set.Ioi 0) 0 := by
  intro L
  have c : ContDiffAt ℝ 1 F (1,0) := (hf _).contDiffAt
  constructor
  · have p₀ : ContDiffAt ℝ 1 (fun v : Coordinates p => ((1:ℝ),v)) 0 := by fun_prop
    exact contDiffAt_const.add (c.comp 0 p₀)
  intro i
  let v := (Pi.single i 1 : Coordinates p)
  have hv : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have path := (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk hv
  have t := (hf (1,0)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)
  exact (t.const_add H).hasDerivWithinAt

end LieMemory
