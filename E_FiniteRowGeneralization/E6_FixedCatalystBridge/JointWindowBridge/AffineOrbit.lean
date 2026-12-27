import Parity
noncomputable section
namespace LieMemory
open Matrix Module
variable {d : ℕ} {G W : Submodule ℝ (Space d)} {C H Z : Space d}

structure Decomposition (G W : Submodule ℝ (Space d)) (C H : Space d) : Prop where
  sub : W ≤ G
  central : ∀ w ∈ W, C*w = w*C
  center_mem : C ∈ G
  span : ∀ X ∈ G, ∃ (r : ℝ), ∃ w ∈ W, X = r • C + w
  anchor_part : H - C ∈ W

theorem affine_image (h : Decomposition G W C H) (a b : ℝ) (z : Space d) (hz : z ∈ W) :
    orbit G (a • C + z) = orbit W (b • C + z) := by
  have e (r t : ℝ) (w : Space d) (hw : w ∈ W) :
      action (r • C + z) (t • C + w) = action z w := by
    change Complex.I • ((_ + _) * (_ + _) - (_ + _) * (_ + _)) = Complex.I • (z*w-w*z)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      h.central z hz, h.central w hw, smul_add, smul_comm t r]
    congr 1
    abel
  have q (r : ℝ) (w : Space d) (hw : w ∈ W) : action (r • C + z) w = action z w := by
    simpa only [zero_smul, zero_add] using e r 0 w hw
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,w,hw,rfl⟩ := h.span x hx
    exact ⟨w,hw,(q b w hw).trans (e a t w hw).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,h.sub hx,(q a x hx).trans (q b x hx).symm⟩

theorem affine_peak (h : Decomposition G W C H) :
    (∃ w ∈ W, degree W (H+w) = peak G) ∧ (∀ w ∈ W, degree W (H+w) ≤ peak G) := by
  constructor
  · obtain ⟨Z,hZ,e⟩ := attained G
    obtain ⟨r,z,hz,rfl⟩ := h.span Z hZ
    refine ⟨z-(H-C), W.sub_mem hz h.anchor_part, ?_⟩
    rw [show H + (z - (H-C)) = (1:ℝ) • C + z by rw [one_smul]; abel,
      ← e, degree, degree, affine_image h r 1 z hz]
  · intro w hw
    have hz : H+w ∈ G := by
      rw [show H+w = C + ((H-C)+w) by abel]
      exact G.add_mem h.center_mem (h.sub (W.add_mem h.anchor_part hw))
    exact (Submodule.finrank_mono (Submodule.map_mono h.sub)).trans (degree_le hz)

end LieMemory
