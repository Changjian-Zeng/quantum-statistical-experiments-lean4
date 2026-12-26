import QuantumCommon.MeanBasic
import Diag

/-! Midpoint reflection. In a common frame, a single left multiplier
takes one endpoint to the midpoint and the midpoint to the other endpoint.
No inverse of a path value is used. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem mean_edge_shift (x y u d : ℝ) :
    exp (d * log (y/x)) * edgeSeg x y u = edgeSeg x y (u+d) := by
  by_cases h : 0 < x ∧ 0 < y
  · simp only [edgeSeg,ite_eq_left h]
    rw [add_mul,Real.exp_add]
    ring
  · simp [edgeSeg,h]

theorem mean_path_shift (V : Sq I) (hv : IsUnit V) (a b : I → ℝ) (d : ℝ) :
    ∃ Y : Sq I, ∀ u, Y * operatorPath V a b u = operatorPath V a b (u+d) := by
  let f (i : I) := exp (d * log (b i/a i))
  refine ⟨V * realDiag f * V⁻¹,?_⟩
  intro u
  have e := Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hv)
  change V * realDiag f * V⁻¹ * (V * realDiag (fun i => edgeSeg (a i) (b i) u) * Vᴴ) =
    V * realDiag (fun i => edgeSeg (a i) (b i) (u+d)) * Vᴴ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V⁻¹ V,e,Matrix.mul_one,
    Matrix.mul_assoc V,realDiag_mul]
  exact congrArg (fun g => V * realDiag g * Vᴴ) (funext fun i => mean_edge_shift (a i) (b i) u d)

theorem mean_frame_schur {A X P Y : Sq I} (h : (fromBlocks A X X P).PosSemidef)
    (hy : Y * A = X) : (P - Y*X).PosSemidef := by
  let G : Sq (I ⊕ I) := fromBlocks Y (-1) 0 0
  have hs := (h.mul_mul_conjTranspose_same G).submatrix (Sum.inl : I → I ⊕ I)
  have e : (G * fromBlocks A X X P * Gᴴ).submatrix
      (Sum.inl : I → I ⊕ I) Sum.inl = P - Y*X := by
    ext i j
    simp only [G,submatrix_apply,fromBlocks_multiply,fromBlocks_conjTranspose,
      fromBlocks_apply₁₁,conjTranspose_zero,conjTranspose_neg,conjTranspose_one,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_one,Matrix.one_mul,hy,
      add_neg_cancel,Matrix.zero_mul,zero_add]
    simp [sub_eq_add_neg]
  rwa [e] at hs

theorem mean_reflect (V : Sq I) (hv : IsUnit V) (a b : I → ℝ) (u t : ℝ) {P : Sq I}
    (h : (fromBlocks (operatorPath V a b u) (operatorPath V a b ((u+t)/2))
      (operatorPath V a b ((u+t)/2)) P).PosSemidef) :
    (P - operatorPath V a b t).PosSemidef := by
  obtain ⟨Y,hY⟩ := mean_path_shift V hv a b ((t-u)/2)
  have h₁ := hY u
  have h₂ := hY ((u+t)/2)
  rw [show u + (t-u)/2 = (u+t)/2 by ring] at h₁
  rw [show (u+t)/2 + (t-u)/2 = t by ring] at h₂
  have hh := mean_frame_schur h h₁
  rwa [h₂] at hh

theorem mean_reflect_le (V : Sq I) (hv : IsUnit V) (a b : I → ℝ) (u t : ℝ) {Z P : Sq I}
    (hZ : (operatorPath V a b u - Z).PosSemidef)
    (h : (fromBlocks Z (operatorPath V a b ((u+t)/2))
      (operatorPath V a b ((u+t)/2)) P).PosSemidef) :
    (P - operatorPath V a b t).PosSemidef := by
  apply mean_reflect V hv a b u t
  have he (U X : Sq I) : fromBlocks Z X X P + blk (U-Z) (0 : Sq I) = fromBlocks U X X P := by
    ext (i|i) (j|j) <;> simp [blk]
  have hh := h.add (blk_posSemidef hZ (PosSemidef.zero : (0 : Sq I).PosSemidef))
  rwa [he] at hh

end QuantumCommon
