import ScalarCone

noncomputable section
namespace JointGrid
universe u
open Set
set_option maxHeartbeats 1500000

variable {R : Type u} [CommRing R] [Algebra ℝ R] {q S : Set R}

theorem scalar_state (h : UnitCone q) (ps : Products S) (st : Stable S q)
    (eig : ∀ z ∈ S, ∃ r : ℝ, ∀ x : R, Line q (r • x - z*x)) :
    ∃ f : R →ₐ[ℝ] ℝ, ∀ x ∈ q, 0 ≤ f x := by
  have addL {x y : R} (a : Line q x) (b : Line q y) : Line q (x+y) :=
    ⟨h.add a.1 b.1, by rw [neg_add]; exact h.add a.2 b.2⟩
  have subL {x y : R} (a : Line q x) (b : Line q y) : Line q (x-y) := by
    rw [sub_eq_add_neg]
    exact addL a ⟨b.2, by simpa only [neg_neg] using b.1⟩
  have mulL {x : R} (a : Line q x) (y : R) : Line q (y*x) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := ps.span y
    rw [sub_mul]
    exact subL ⟨st hu a.1, by rw [← mul_neg]; exact st hu a.2⟩
      ⟨st hv a.1, by rw [← mul_neg]; exact st hv a.2⟩
  let ι := algebraMap ℝ R
  have rep (x : R) : ∃ r : ℝ, Line q (ι r - x) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := ps.span x
    obtain ⟨a,ha⟩ := eig u hu
    obtain ⟨b,hb⟩ := eig v hv
    refine ⟨a-b, ?_⟩
    rw [map_sub,sub_sub_sub_comm]
    simpa only [ι,Algebra.algebraMap_eq_smul_one,mul_one] using subL (ha 1) (hb 1)
  choose f hf using rep
  have pos {r : ℝ} (a : ι r ∈ q) : 0 ≤ r :=
    h.real (by simpa only [ι,Algebra.algebraMap_eq_smul_one] using a)
  have eq {x : R} {r : ℝ} (a : Line q (ι r - x)) : f x = r := by
    apply le_antisymm
    · apply sub_nonneg.mp
      apply pos
      rw [map_sub,← sub_sub_sub_cancel_right (ι r) (ι (f x)) x]
      exact (subL a (hf x)).1
    · apply sub_nonneg.mp
      apply pos
      rw [map_sub,← sub_sub_sub_cancel_right (ι (f x)) (ι r) x]
      exact (subL (hf x) a).1
  have z : Line q (0:R) := ⟨h.zero, by simpa only [neg_zero] using h.zero⟩
  let F : R →ₐ[ℝ] ℝ := {
    toFun := f
    map_one' := eq (by rw [map_one,sub_self]; exact z)
    map_zero' := eq (by rw [map_zero,sub_self]; exact z)
    map_add' := fun x y => eq (by
      rw [map_add,add_sub_add_comm]
      exact addL (hf x) (hf y))
    map_mul' := fun x y => eq (by
      rw [map_mul]
      convert addL (mulL (hf y) (ι (f x))) (mulL (hf x) y) using 1
      ring)
    commutes' := fun r => eq (by
      change Line q (ι r - ι r)
      rw [sub_self]
      exact z)
  }
  refine ⟨F, fun x hx => ?_⟩
  change 0 ≤ f x
  apply pos
  simpa only [sub_add_cancel] using h.add (hf x).1 hx

end JointGrid
#print axioms JointGrid.scalar_state
