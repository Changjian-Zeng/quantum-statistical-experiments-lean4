import OpenEdge
import CircleAlgebra

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {U : Space d}

theorem rotated_circle_data (S R : LineData d) (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h : ∀ u, R.P u = Uᴴ * S.P u * U) (t : BoundaryCircle) :
    circleData R.P t = Uᴴ * circleData S.P t * U := by
  have e : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  unfold circleData edgeField
  split
  · exact h _
  split
  · rw [h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv e,
      Matrix.inv_eq_right_inv e,Matrix.mul_assoc]
  · rw [Matrix.mul_one,e]

theorem rotated_factors (S R : LineData d) (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h : ∀ u, R.P u = Uᴴ * S.P u * U) :
    ∀ᵐ t ∂circleLaw, R.forward t = Uᴴ * S.forward t * U ∧
      R.backward t = Uᴴ * S.backward t * U := by
  have e : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have p : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  let J t := Uᴴ * S.forward t * U
  let K t := Uᴴ * S.backward t * U
  have regular {G : BoundaryCircle → Space d} (g : RegularField G) :
      RegularField (fun t => (G t)ᵀ) :=
    ⟨⟨fun i j => g.1.1 j i,fun i j => g.1.2 j i⟩,fun i j => g.2 j i⟩
  have j := ((RegularField.const Uᴴ).mul S.pair.regular_forward).mul (RegularField.const U)
  have k := ((RegularField.const Uᴴ).mul S.pair.regular_backward).mul (RegularField.const U)
  have mul (X Y : Space d) : Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,p,Matrix.one_mul]
  have inv : ∀ᵐ t ∂circleLaw, J t * K t = 1 ∧ K t * J t = 1 := by
    filter_upwards [S.pair.boundary] with t ht
    simp only [J,K,mul,ht.1,ht.2.1,Matrix.mul_one,e,and_self]
  have gram : ∀ᵐ t ∂circleLaw, ((R.forward t)ᵀ)ᴴ * (R.forward t)ᵀ =
      ((J t)ᵀ)ᴴ * (J t)ᵀ := by
    filter_upwards [S.pair.boundary,R.pair.boundary] with t hs hr
    have v : R.forward t * (R.forward t)ᴴ = J t * (J t)ᴴ := by
      unfold J
      rw [hr.2.2,rotated_circle_data S R hu h,← hs.2.2,conjTranspose_mul,conjTranspose_mul,
        conjTranspose_conjTranspose,← Matrix.mul_assoc Uᴴ (S.forward t)ᴴ,mul]
    have w := congrArg Matrix.transpose v
    rw [transpose_mul,transpose_mul] at w
    exact w
  have q : ∀ᵐ t ∂circleLaw, (J t)ᵀ * (K t)ᵀ = 1 ∧ (K t)ᵀ * (J t)ᵀ = 1 := by
    filter_upwards [inv] with t ht
    rw [← transpose_mul,← transpose_mul,ht.1,ht.2,transpose_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨V,_,hv⟩ := boundary_uniqueness R.pair.transposed.regular.1
    R.pair.transposed.regular.2 (regular j).boundary (regular k).boundary
    gram R.pair.transposed.unit q
  have center := disk_zero_left R.pair.transposed.forward V hv
  change (diskMatrix J 0)ᵀ = V * (diskMatrix R.forward 0)ᵀ at center
  have hs := S.pair.origin.1
  have hr := R.pair.origin.1
  rw [stripMatrix,stripCoordinate_zero] at hs hr
  unfold J at center
  rw [((RegularField.const Uᴴ).mul S.pair.regular_forward).center_mul (RegularField.const U),
    (RegularField.const Uᴴ).center_mul S.pair.regular_forward,RegularField.center_const,
    RegularField.center_const,hs,hr,Matrix.mul_one,e,transpose_one,Matrix.mul_one] at center
  filter_upwards [hv,inv,R.pair.boundary] with t ht hi hr
  rw [← center,Matrix.one_mul] at ht
  have a : R.forward t = J t := Matrix.transpose_injective ht.symm
  exact ⟨a,Matrix.right_inv_eq_left_inv hr.1 (by rw [a]; exact hi.2)⟩

theorem rotated_continued (S R : LineData d) (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h : ∀ u, R.P u = Uᴴ * S.P u * U) (z : ℂ) :
    continued R z = Uᴴ * continued S z * U := by
  have e : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have p : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  let k : Space d ≃ₗ[ℂ] Space d :=
    { toFun := fun X => Uᴴ * X * U
      invFun := fun X => U * X * Uᴴ
      left_inv := by
        intro X
        simp only [Matrix.mul_assoc,p,Matrix.mul_one]
        rw [← Matrix.mul_assoc,p,Matrix.one_mul]
      right_inv := by
        intro X
        simp only [Matrix.mul_assoc,e,Matrix.mul_one]
        rw [← Matrix.mul_assoc,e,Matrix.one_mul]
      map_add' := by intro X Y; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro c X; simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  let L := k.toContinuousLinearEquiv
  change _ = L (continued S z)
  rw [continued,continued,map_add,show L 1 = 1 by change Uᴴ * 1 * U = 1; rw [Matrix.mul_one,e],
    cauchyField,cauchyField,← L.integral_comp_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [rotated_factors S R hu h] with t ht
  rw [map_smul,map_sub,ht.1,ht.2,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,← Matrix.mul_assoc Uᴴ]
  rfl

end LieMemory
