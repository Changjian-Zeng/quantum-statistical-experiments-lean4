import ScalarCone

noncomputable section
namespace JointGrid
universe u
open Set
set_option maxHeartbeats 2500000
variable {R : Type u} [CommRing R] [Algebra ℝ R] {q S : Set R}

theorem maximal_cone (h : UnitCone q) (hs : Stable S q) :
    ∃ p : Set R, q ⊆ p ∧ UnitCone p ∧ Stable S p ∧ Extreme S p := by
  let F := {p : Set R | UnitCone p ∧ Stable S p}
  have upper (c : Set (Set R)) (sub : c ⊆ F) (ch : IsChain (· ⊆ ·) c) (hn : c.Nonempty) :
      ∃ p ∈ F, ∀ t ∈ c, t ⊆ p := by
    obtain ⟨b,hb⟩ := hn
    have inc : ∀ t ∈ c, t ⊆ ⋃₀ c := fun t ht _ hx => mem_sUnion.mpr ⟨t,ht,hx⟩
    refine ⟨⋃₀ c,⟨⟨inc b hb (sub hb).1.one,?_,?_,?_,?_⟩,?_⟩,inc⟩
    · intro x y hx hy
      obtain ⟨a,ha,xa⟩ := mem_sUnion.mp hx
      obtain ⟨d,hd,yd⟩ := mem_sUnion.mp hy
      obtain ⟨e,he,ae,de⟩ := ch.directedOn a ha d hd
      exact inc e he ((sub he).1.add (ae xa) (de yd))
    · intro r x hr hx
      obtain ⟨a,ha,xa⟩ := mem_sUnion.mp hx
      exact inc a ha ((sub ha).1.scale hr xa)
    · intro hx
      obtain ⟨a,ha,xa⟩ := mem_sUnion.mp hx
      exact (sub ha).1.proper xa
    · intro x
      obtain ⟨r,hr,hx⟩ := (sub hb).1.bound x
      exact ⟨r,hr,inc b hb hx⟩
    · intro x y hx hy
      obtain ⟨a,ha,ya⟩ := mem_sUnion.mp hy
      exact inc a ha ((sub ha).2 hx ya)
  obtain ⟨p,qp,⟨hp,sp⟩,mx⟩ := zorn_subset_nonempty F upper q ⟨h,hs⟩
  exact ⟨p,qp,hp,sp,fun {_} hc sc sub => mx ⟨hc,sc⟩ sub⟩

theorem extreme_line (h : UnitCone q) (st : Stable S q) (ex : Extreme S q)
    {z : R} {r : ℝ} (bad : ∀ x : R, r • x - z*x - 1 ∉ q) (x : R) :
    Line q (r • x - z*x) := by
  let p := {y : R | ∃ t : R, y + (r • t - z*t) ∈ q}
  have sub : q ⊆ p := fun y hy => ⟨0,by simpa using hy⟩
  have hp : UnitCone p := by
    refine ⟨sub h.one,?_,?_,?_,?_⟩
    · rintro a b ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨u+v,?_⟩
      rw [smul_add,mul_add,show a+b+(r • u+r • v-(z*u+z*v)) =
          (a+(r • u-z*u))+(b+(r • v-z*v)) by abel]
      exact h.add hu hv
    · rintro c a hc ⟨u,hu⟩
      refine ⟨c • u,?_⟩
      rw [smul_comm r c,mul_smul_comm,← smul_sub,← smul_add]
      exact h.scale hc hu
    · rintro ⟨u,hu⟩
      exact bad u (by rwa [sub_eq_add_neg _ 1,add_comm])
    · intro y
      obtain ⟨c,hc,hy⟩ := h.bound y
      exact ⟨c,hc,sub hy⟩
  have sp : Stable S p := by
    rintro a b ha ⟨u,hu⟩
    refine ⟨a*u,?_⟩
    rw [← mul_smul_comm,mul_left_comm z a,← mul_sub,← mul_add]
    exact st ha hu
  have back := ex hp sp sub
  exact ⟨back ⟨-x,by rw [smul_neg,mul_neg,neg_sub_neg,sub_add_sub_cancel,sub_self]; exact h.zero⟩,
    back ⟨x,by rw [neg_add_cancel]; exact h.zero⟩⟩

end JointGrid
#print axioms JointGrid.maximal_cone
#print axioms JointGrid.extreme_line
