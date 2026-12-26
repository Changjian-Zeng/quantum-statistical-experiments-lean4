import ConeRadius

noncomputable section
namespace JointGrid
universe u
open Set

variable {R : Type u} [CommRing R] [Algebra ℝ R] {q S : Set R} {w : R}

theorem strict_witness (h : UnitCone q) (ps : Products S) (st : Stable S q)
    (sep : ∀ f : R →ₐ[ℝ] ℝ, (∀ t ∈ q, 0 ≤ f t) → 0 < f w) :
    ∃ z ∈ S, z ≠ 0 ∧ w*z - 1 ∈ q := by
  let p : Set R := {y | ∃ z ∈ S, y + w*z ∈ q}
  have sub : q ⊆ p := by
    intro y hy
    have z : (0:R) ∈ S := by
      simpa using ps.scale (show (0:ℝ) ≤ 0 from le_rfl) ps.one
    exact ⟨0,z,by simpa using hy⟩
  have sp : Stable S p := by
    rintro x y hx ⟨z,hz,a⟩
    refine ⟨x*z,ps.mul hx hz,?_⟩
    rw [mul_left_comm w x,← mul_add]
    exact st hx a
  have bad : (-1:R) ∈ p := by
    by_contra hp
    have cp : UnitCone p := by
      refine ⟨sub h.one,?_,?_,hp,?_⟩
      · rintro x y ⟨u,hu,a⟩ ⟨v,hv,b⟩
        refine ⟨u+v,ps.add hu hv,?_⟩
        rw [mul_add,add_add_add_comm]
        exact h.add a b
      · rintro r x hr ⟨z,hz,a⟩
        refine ⟨r • z,ps.scale hr hz,?_⟩
        rw [mul_smul_comm,← smul_add]
        exact h.scale hr a
      · intro x
        obtain ⟨c,hc,a⟩ := h.bound x
        exact ⟨c,hc,sub a⟩
    obtain ⟨f,hf⟩ := cone_state cp ps sp
    have pos := sep f (fun t ht => hf t (sub ht))
    have neg := hf (-w) ⟨1,ps.one,by simpa using h.zero⟩
    rw [map_neg] at neg
    exact pos.not_ge (neg_nonneg.mp neg)
  obtain ⟨z,hz,a⟩ := bad
  refine ⟨z,hz,?_,?_⟩
  · rintro rfl
    exact h.proper (by simpa using a)
  · rwa [sub_eq_add_neg,add_comm]

end JointGrid
#print axioms JointGrid.strict_witness
