import AbsorbSum
import DifferenceRing
import RealStructure
import StrictWitness
noncomputable section
namespace JointGrid
universe u
open scoped NNReal
set_option maxHeartbeats 2400000
variable {A R : Type u} [CommSemiring A] [Algebra ℝ≥0 A] [CommRing R] [Algebra ℝ R]
    {P : A → A → Prop} {x y : A} {f : A →+* R}

theorem lifted_read (h : Compatible P) (hf : Realization f) (hy : y ≠ 0)
    (read : Comparable P x y) {c : ℝ≥0} (hc : 1 < c)
    (g : R →ₐ[ℝ] ℝ) (pos : ∀ v ∈ orderSet P f, 0 ≤ g v) :
    0 < g (f (c • y) - f x) := by
  have mo (a b : A) (ab : P a b) : g (f a) ≤ g (f b) := by
    simpa only [map_sub,sub_nonneg] using pos _ ⟨_,_,ab,rfl⟩
  have le : g (f x) ≤ g (f y) := read (g.toRingHom.comp f) mo
  obtain ⟨t,ht⟩ := h.lower y hy
  have u := mo _ _ ht
  rw [map_one,map_one,hf.scale,map_smul,smul_eq_mul] at u
  have yp : 0 < g (f y) := pos_of_mul_pos_right (zero_lt_one.trans_le u) t.coe_nonneg
  rw [map_sub,hf.scale,map_smul,smul_eq_mul,sub_pos]
  exact le.trans_lt (lt_mul_of_one_lt_left yp (by exact_mod_cast hc))

omit [Algebra ℝ R] in
theorem from_difference (h : Compatible P) (df : ∀ a b, f a = f b → ∃ z, a+z=b+z)
    {z : A} (eq : (f y - f x)*f z - 1 ∈ orderSet P f) :
    ∃ u, P (x*z+u) (y*z+u) := by
  obtain ⟨a,b,p,e⟩ := eq
  have j : f (y*z+a) = f (x*z+1+b) := by
    simp only [map_add,map_mul,map_one]
    linear_combination e
  obtain ⟨v,d⟩ := df _ _ j
  refine ⟨a+v,?_⟩
  rw [← add_assoc,← add_assoc,d]
  have q : P (x*z) (x*z+1) := by simpa using h.add (h.refl (x*z)) (h.zero 1)
  exact h.add (h.add q p) (h.refl v)

theorem auxiliary_order (h : Compatible P) (hy : y ≠ 0) (read : Comparable P x y)
    {b : ℝ≥0} (hb : 1 < b) : ∃ z : A, z ≠ 0 ∧ P (x*z) (b • (y*z)) := by
  obtain ⟨R,ring,f,span,diff⟩ := difference_ring A
  obtain ⟨alg,scale⟩ := real_structure f
  have hf : Realization f := ⟨span,diff,scale⟩
  obtain ⟨c,lc,uc⟩ := exists_between hb
  obtain ⟨_,⟨z,rfl⟩,nz,step⟩ :=
    strict_witness (unit_order h hf) (positive_mul hf) (positive_stable h f)
      (lifted_read h hf hy read lc)
  have zn : z ≠ 0 := fun e => nz (by rw [e,map_zero])
  have cp := zero_lt_one.trans lc
  have cy : c • y ≠ 0 := by
    intro bad
    have t := congrArg (fun x : A => c⁻¹ • x) bad
    simp only [inv_smul_smul₀ cp.ne',smul_zero] at t
    exact hy t
  obtain ⟨u,r⟩ := from_difference h diff step
  have d : 1 < b/c := (one_lt_div cp).mpr uc
  refine ⟨z,zn,?_⟩
  simpa only [smul_mul_assoc,smul_smul,div_mul_cancel₀ _ cp.ne'] using
    absorb_sum h (prod_ne h cy zn) r d

end JointGrid
#print axioms JointGrid.lifted_read
#print axioms JointGrid.from_difference
#print axioms JointGrid.auxiliary_order
