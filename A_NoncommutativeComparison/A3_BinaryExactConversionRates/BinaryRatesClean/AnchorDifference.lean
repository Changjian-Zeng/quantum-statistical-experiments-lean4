import Mathlib
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

noncomputable section
namespace AnchorRates
universe u
open Algebra (GrothendieckAddGroup)
open Algebra.GrothendieckAddGroup (lift of lift_apply lift_symm_apply)
set_option maxHeartbeats 3000000

variable {A : Type u} [CommSemiring A]

theorem diff_lift_of {G : Type u} [AddCommGroup G] (f : A →+ G) (x : A) :
    lift f (of x) = f x := by
  have h := lift.symm_apply_apply f
  rw [lift_symm_apply] at h
  exact DFunLike.congr_fun h x

theorem diff_span (x : GrothendieckAddGroup A) : ∃ a b : A, x = of a - of b := by
  let f := AddMonoidHom.id (GrothendieckAddGroup A)
  have h := lift_apply (lift.symm f) x
  rw [Equiv.apply_symm_apply,lift_symm_apply] at h
  exact ⟨_,_,h⟩

theorem diff_eq {a b : A} (h : of a = of b) : ∃ z, a + z = b + z := by
  obtain ⟨z,e⟩ := ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid A)).eq_iff_exists).mp h
  exact ⟨z,by rw [add_comm a,add_comm b,e]⟩

def diff_action (A : Type u) [CommSemiring A] :
    A →+ GrothendieckAddGroup A →+ GrothendieckAddGroup A :=
  AddMonoidHom.mk' (fun x => lift (of.comp (AddMonoidHom.mulLeft x))) (by
    intro x y
    apply AddMonoidHom.ext
    intro t
    obtain ⟨a,b,rfl⟩ := diff_span t
    simp only [AddMonoidHom.add_apply,map_sub,diff_lift_of,AddMonoidHom.comp_apply,
      show ∀ a b : A, AddMonoidHom.mulLeft a b = a*b from fun _ _ => rfl,add_mul,map_add])

def diff_mul (A : Type u) [CommSemiring A] :
    GrothendieckAddGroup A →+ GrothendieckAddGroup A →+ GrothendieckAddGroup A :=
  lift (diff_action A)

theorem diff_mul_of (a b : A) : diff_mul A (of a) (of b) = of (a*b) := by
  rw [diff_mul,diff_lift_of]
  exact diff_lift_of (of.comp (AddMonoidHom.mulLeft a)) b

theorem diff_mul_comm (x y : GrothendieckAddGroup A) : diff_mul A x y = diff_mul A y x := by
  obtain ⟨a,b,rfl⟩ := diff_span x
  obtain ⟨c,d,rfl⟩ := diff_span y
  simp only [map_sub,AddMonoidHom.sub_apply,diff_mul_of,mul_comm]
  abel

theorem diff_one_mul (x : GrothendieckAddGroup A) : diff_mul A (of 1) x = x := by
  obtain ⟨a,b,rfl⟩ := diff_span x
  simp only [map_sub,diff_mul_of,one_mul]

theorem diff_mul_assoc (x y z : GrothendieckAddGroup A) :
    diff_mul A (diff_mul A x y) z = diff_mul A x (diff_mul A y z) := by
  obtain ⟨a,b,rfl⟩ := diff_span x
  obtain ⟨c,d,rfl⟩ := diff_span y
  obtain ⟨e,f,rfl⟩ := diff_span z
  simp only [map_sub,AddMonoidHom.sub_apply,diff_mul_of,mul_assoc]

theorem difference_ring (A : Type u) [CommSemiring A] :
    ∃ (R : Type u) (_ : CommRing R) (f : A →+* R),
      (∀ x : R, ∃ a b : A, x = f a - f b) ∧ (∀ a b, f a = f b → ∃ z, a+z=b+z) := by
  let _ : CommRing (GrothendieckAddGroup A) :=
    { (inferInstance : AddCommGroup (GrothendieckAddGroup A)) with
      one := of (1:A)
      mul := fun x y => diff_mul A x y
      mul_assoc := diff_mul_assoc
      mul_comm := diff_mul_comm
      one_mul := diff_one_mul
      mul_one := fun x => (diff_mul_comm x _).trans (diff_one_mul x)
      zero_mul := fun x => by change diff_mul A 0 x = 0; rw [map_zero]; rfl
      mul_zero := fun x => map_zero (diff_mul A x)
      left_distrib := fun x y z => map_add (diff_mul A x) y z
      right_distrib := fun x y z => DFunLike.congr_fun (map_add (diff_mul A) x y) z }
  let f : A →+* GrothendieckAddGroup A :=
    { of with
      map_one' := rfl
      map_mul' := fun a b => (diff_mul_of a b).symm }
  exact ⟨GrothendieckAddGroup A,inferInstance,f,diff_span,fun _ _ h => diff_eq h⟩

end AnchorRates
#print axioms AnchorRates.diff_lift_of
#print axioms AnchorRates.diff_span
#print axioms AnchorRates.diff_eq
#print axioms AnchorRates.diff_action
#print axioms AnchorRates.diff_mul
#print axioms AnchorRates.diff_mul_of
#print axioms AnchorRates.diff_mul_comm
#print axioms AnchorRates.diff_one_mul
#print axioms AnchorRates.diff_mul_assoc
#print axioms AnchorRates.difference_ring