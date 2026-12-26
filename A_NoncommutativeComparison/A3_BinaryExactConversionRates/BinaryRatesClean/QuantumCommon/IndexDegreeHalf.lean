import QuantumCommon.IndexPath
import QuantumCommon.Pairs

/-! A componentwise certificate for the midpoint of two positive diagonal rows. -/
noncomputable section
namespace QuantumCommon
open Matrix

theorem indexDegree_edge_half {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : z ^ 2 = x * y) : edgeSeg x y (1/2) = z := by
  rw [edgeSeg, ite_eq_left (show 0 < x ∧ 0 < y from ⟨hx,hy⟩)]
  have hs : Real.exp (1/2 * Real.log (y/x)) ^ 2 = y/x := by
    rw [sq, ← Real.exp_add, show 1/2 * Real.log (y/x) + 1/2 * Real.log (y/x) =
      Real.log (y/x) by ring, Real.exp_log (div_pos hy hx)]
  apply (sq_eq_sq₀ (mul_pos hx (Real.exp_pos _)).le hz.le).mp
  rw [mul_pow, hs, he, sq, mul_assoc, mul_div_cancel₀ _ hx.ne']

theorem indexDegree_diag_half {ι : Type} [Fintype ι] [DecidableEq ι]
    (x y z : ι → ℝ) (h : ∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i ∧ z i ^ 2 = x i * y i) :
    HasMean (diagLaw x) (diagLaw y) (1/2) (diagLaw z) := by
  refine ⟨1,x,y,isUnit_one,(fun i => (h i).1.le),(fun i => (h i).2.1.le),?_,?_,?_⟩
  · simp [diagLaw, pairField]
  · simp [diagLaw, pairField]
  · have he : (fun i => edgeSeg (x i) (y i) (1/2)) = z := by
      funext i
      exact indexDegree_edge_half (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2
    rw [operatorPath, he]
    simp [diagLaw, pairField]

end QuantumCommon
