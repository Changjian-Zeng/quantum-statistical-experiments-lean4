import Representation
noncomputable section
namespace LieMemory
open Matrix Module Function
open scoped InnerProductSpace
variable {d m : ℕ}

abbrev TensorWord (d m : ℕ) := Fin m → Fin d
abbrev TensorVec (d m : ℕ) := EuclideanSpace ℂ (TensorWord d m)
abbrev TensorMat (d m : ℕ) := Matrix (TensorWord d m) (TensorWord d m) ℂ

def siteMatrix (i : Fin m) : Space d →ₗ[ℂ] TensorMat d m where
  toFun X := Matrix.of fun x y => if update x i (y i) = y then X (x i) (y i) else 0
  map_add' := by
    intro X Y
    ext x y
    simp only [of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' := by
    intro r X
    ext x y
    simp only [of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

theorem site_entry (i : Fin m) (X : Space d) (x y : TensorWord d m) :
    siteMatrix i X x y = ∑ j, if update x i j = y then X (x i) j else 0 := by
  rw [Finset.sum_eq_single (y i)]
  · rfl
  · intro j _ h
    have ne : update x i j ≠ y := fun e => h (by simpa using congrFun e i)
    simp [ne]
  · simp

theorem tensor_site_action (i : Fin m) (X : Space d) (v : TensorVec d m) (x : TensorWord d m) :
    toEuclideanLin (siteMatrix i X) v x = ∑ j, X (x i) j * v (update x i j) := by
  change (∑ y, siteMatrix i X x y * v y) = _
  simp only [site_entry, Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem tensor_site_star (i : Fin m) (X : Space d) : siteMatrix i Xᴴ = (siteMatrix i X)ᴴ := by
  ext x y
  have iff : update x i (y i) = y ↔ update y i (x i) = x := by
    constructor
    · intro e
      rw [← e,update_idem,update_eq_self]
    · intro e
      rw [← e,update_idem,update_eq_self]
  simp only [siteMatrix,LinearMap.coe_mk,AddHom.coe_mk,of_apply,conjTranspose_apply,iff]
  split <;> simp

theorem tensor_product_apply (A B : TensorMat d m) (v : TensorVec d m) :
    toEuclideanLin (A*B) v = toEuclideanLin A (toEuclideanLin B v) :=
  LinearMap.congr_fun (toLpLin_mul 2 2 2 A B) v

theorem site_product (i : Fin m) (X Y : Space d) :
    siteMatrix i (X*Y) = siteMatrix i X * siteMatrix i Y := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [tensor_product_apply,tensor_site_action,tensor_site_action]
  simp only [tensor_site_action,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,update_self,update_idem,
    mul_assoc]
  rw [Finset.sum_comm]

theorem tensor_site_commute {i j : Fin m} (ne : i ≠ j) (X Y : Space d) :
    Commute (siteMatrix i X) (siteMatrix j Y) := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [tensor_product_apply,tensor_product_apply,tensor_site_action,tensor_site_action]
  simp only [tensor_site_action,Finset.mul_sum,update_of_ne ne,update_of_ne ne.symm,update_comm ne]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def tensorMatrix (m : ℕ) : Space d →ₗ[ℂ] TensorMat d m := ∑ i : Fin m, siteMatrix i

theorem tensor_expand (X : Space d) : tensorMatrix m X = ∑ i : Fin m, siteMatrix i X :=
  LinearMap.sum_apply _ _ _

theorem site_bracket (i : Fin m) (X Y : Space d) :
    siteMatrix i (commutator X Y) =
      siteMatrix i X * tensorMatrix m Y - tensorMatrix m Y * siteMatrix i X := by
  rw [tensor_expand,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · change siteMatrix i (X*Y-Y*X) = _
    rw [map_sub,site_product,site_product]
  · intro j _ ne
    exact sub_eq_zero.mpr (tensor_site_commute ne.symm X Y).eq
  · simp

theorem tensor_bracket (X Y : Space d) :
    tensorMatrix m (commutator X Y) =
      tensorMatrix m X * tensorMatrix m Y - tensorMatrix m Y * tensorMatrix m X := by
  rw [tensor_expand,tensor_expand X,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => site_bracket i X Y

def tensorAction (m : ℕ) : Space d →ₗ[ℂ] End ℂ (TensorVec d m) :=
  toEuclideanLin.toLinearMap.comp (tensorMatrix m)

theorem tensor_commutator (X Y : Space d) :
    tensorAction m (commutator X Y) =
      tensorAction m X * tensorAction m Y - tensorAction m Y * tensorAction m X := by
  change toEuclideanLin (tensorMatrix m (commutator X Y)) = _
  rw [tensor_bracket,map_sub]
  exact congrArg₂ (· - ·) (toLpLin_mul 2 2 2 _ _) (toLpLin_mul 2 2 2 _ _)

theorem tensor_adjoint (m : ℕ) (X : Space d) :
    tensorAction m Xᴴ = LinearMap.adjoint (tensorAction m X) := by
  change toEuclideanLin (tensorMatrix m Xᴴ) = LinearMap.adjoint (toEuclideanLin (tensorMatrix m X))
  rw [← toEuclideanLin_conjTranspose_eq_adjoint,tensor_expand,tensor_expand,conjTranspose_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => tensor_site_star i X)

theorem tensor_adjoint_closed {G : Submodule ℝ (Space d)} (hh : G ≤ hermitianPart d) (m : ℕ) :
    ∀ x : complexForm G, ∃ y : complexForm G,
      ∀ u v : TensorVec d m, ⟪u,tensorAction m x.val v⟫_ℂ = ⟪tensorAction m y.val u,v⟫_ℂ := by
  intro x
  refine ⟨⟨x.valᴴ,adjoint_mem hh x.property⟩,fun u v => ?_⟩
  exact (LinearMap.adjoint_inner_left (tensorAction m x.val) v u).symm.trans
    (by rw [← tensor_adjoint])

end LieMemory
