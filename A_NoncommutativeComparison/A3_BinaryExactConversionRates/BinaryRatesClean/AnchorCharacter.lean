import Mathlib

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] (ν : A →ₐ[ℝ] ℝ)

def act (a : A) (v : ν.toLinearMap.ker) : ν.toLinearMap.ker :=
  ⟨a * v.val, by
    have p : ν v.val = 0 := v.property
    change ν (a * v.val) = 0
    rw [map_mul,p,mul_zero]⟩

theorem act_val (a : A) (v : ν.toLinearMap.ker) : (act ν a v).val = a * v.val := rfl

theorem act_mul (a b : A) (v : ν.toLinearMap.ker) :
    act ν (a*b) v = act ν a (act ν b v) :=
  Subtype.ext (mul_assoc a b v.val)

def actionMap (v : ν.toLinearMap.ker) : A →ₗ[ℝ] ν.toLinearMap.ker where
  toFun a := act ν a v
  map_add' a b := Subtype.ext (add_mul a b v.val)
  map_smul' r a := Subtype.ext (smul_mul_assoc r a v.val)

def centered : A →ₗ[ℝ] ν.toLinearMap.ker where
  toFun a := ⟨a - ν a • (1:A), by
    change ν (a - ν a • (1:A)) = 0
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]⟩
  map_add' a b := by
    apply Subtype.ext
    change a+b - ν (a+b) • (1:A) = a - ν a • (1:A) + (b - ν b • (1:A))
    rw [map_add,add_smul]
    abel
  map_smul' r a := by
    apply Subtype.ext
    change r • a - ν (r • a) • (1:A) = r • (a - ν a • (1:A))
    rw [map_smul,smul_sub,smul_eq_mul,mul_smul]

theorem centered_val (a : A) : (centered ν a).val = a - ν a • (1:A) := rfl

theorem centered_mem (v : ν.toLinearMap.ker) : centered ν v.val = v := by
  have p : ν v.val = 0 := v.property
  apply Subtype.ext
  rw [centered_val,p,zero_smul,sub_zero]

theorem centered_mul (a b : A) :
    centered ν (a*b) = act ν a (centered ν b) + ν b • centered ν a := by
  apply Subtype.ext
  change a*b - ν (a*b) • (1:A) = a*(b - ν b • (1:A)) + ν b • (a - ν a • (1:A))
  rw [map_mul,mul_sub,mul_smul_comm,mul_one,smul_sub,smul_smul,mul_comm (ν b)]
  abel

variable (e : ν.toLinearMap.ker) (ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ) (he : ℓ e = 1)
    (h : ∀ (a : A) (v : ν.toLinearMap.ker), ℓ (act ν a v) = ℓ (act ν a e) * ℓ v)

def character : A →ₐ[ℝ] ℝ where
  toFun a := ℓ (act ν a e)
  map_zero' := map_zero (ℓ.comp (actionMap ν e))
  map_one' := by
    have p : act ν 1 e = e := Subtype.ext (one_mul e.val)
    rw [p,he]
  map_add' a b := map_add (ℓ.comp (actionMap ν e)) a b
  map_mul' a b := by rw [act_mul,h]
  commutes' r := by
    have p : act ν (algebraMap ℝ A r) e = r • e :=
      Subtype.ext (Algebra.smul_def r e.val).symm
    change ℓ (act ν (algebraMap ℝ A r) e) = r
    rw [p,map_smul,he,smul_eq_mul,mul_one]

def tangent : A →ₗ[ℝ] ℝ := ℓ.comp (centered ν)

theorem tangent_mem (v : ν.toLinearMap.ker) : tangent ν ℓ v.val = ℓ v := by
  change ℓ (centered ν v.val) = ℓ v
  rw [centered_mem]

theorem character_apply (a : A) : character ν e ℓ he h a = ℓ (act ν a e) := rfl

theorem character_mem (v : ν.toLinearMap.ker) :
    character ν e ℓ he h v.val = character ν e ℓ he h e.val * ℓ v := by
  have p : act ν v.val e = act ν e.val v := Subtype.ext (mul_comm _ _)
  rw [character_apply,p,h e.val v,character_apply]

theorem character_anchor (z : character ν e ℓ he h e.val = 0) :
    character ν e ℓ he h = ν := by
  apply AlgHom.ext
  intro a
  have p := character_mem ν e ℓ he h (centered ν a)
  rw [centered_val,map_sub,map_smul,map_one,smul_eq_mul,mul_one,z,zero_mul] at p
  exact sub_eq_zero.mp p

theorem tangent_rule (z : character ν e ℓ he h e.val = 0) (a b : A) :
    tangent ν ℓ (a*b) = ν a * tangent ν ℓ b + tangent ν ℓ a * ν b := by
  change ℓ (centered ν (a*b)) = ν a * ℓ (centered ν b) + ℓ (centered ν a) * ν b
  rw [centered_mul,map_add,map_smul,h a (centered ν b),← character_apply ν e ℓ he h,
    character_anchor ν e ℓ he h z,smul_eq_mul,mul_comm (ν b)]

end AnchorRates
#print axioms AnchorRates.act
#print axioms AnchorRates.act_val
#print axioms AnchorRates.act_mul
#print axioms AnchorRates.actionMap
#print axioms AnchorRates.centered
#print axioms AnchorRates.centered_val
#print axioms AnchorRates.centered_mem
#print axioms AnchorRates.centered_mul
#print axioms AnchorRates.character
#print axioms AnchorRates.tangent
#print axioms AnchorRates.tangent_mem
#print axioms AnchorRates.character_apply
#print axioms AnchorRates.character_mem
#print axioms AnchorRates.character_anchor
#print axioms AnchorRates.tangent_rule