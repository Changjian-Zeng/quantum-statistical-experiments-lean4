import Mathlib

noncomputable section
namespace FlagOrder
open Set
set_option maxHeartbeats 1600000

variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure Strict (P : Set E) : Prop where
  no : 0 ∉ P
  add : ∀ {x y}, x ∈ P → y ∈ P → x+y ∈ P
  scale : ∀ {r : ℝ} {x}, 0 < r → x ∈ P → r • x ∈ P

def Complete (P : Set E) := Strict P ∧ ∀ x : E, x ≠ 0 → x ∈ P ∨ -x ∈ P

theorem extend {P : Set E} (a : Strict P) {x : E} (hx : x ≠ 0) (neg : -x ∉ P) :
    ∃ Q : Set E, Strict Q ∧ P ⊆ Q ∧ x ∈ Q := by
  let Q : Set E := {y | ∃ t : ℝ, 0 ≤ t ∧ (y - t • x ∈ P ∨ (0 < t ∧ y = t • x))}
  have sub : P ⊆ Q := fun y hy => ⟨0,le_rfl,Or.inl (by simpa using hy)⟩
  refine ⟨Q,⟨?_,?_,?_⟩,sub,1,zero_le_one,Or.inr ⟨one_pos,(one_smul _ _).symm⟩⟩
  · rintro ⟨t,ht,h|⟨p,b⟩⟩
    · rcases ht.eq_or_lt with e|p
      · exact a.no (by simpa [← e] using h)
      apply neg
      simpa [smul_smul,p.ne'] using a.scale (inv_pos.mpr p) h
    exact (smul_ne_zero p.ne' hx) b.symm
  · rintro y z ⟨s,hs,h⟩ ⟨t,ht,k⟩
    refine ⟨s+t,add_nonneg hs ht,?_⟩
    rw [add_smul,add_sub_add_comm]
    rcases h with h|⟨p,rfl⟩ <;> rcases k with k|⟨q,rfl⟩
    · exact Or.inl (a.add h k)
    · exact Or.inl (by simpa using h)
    · exact Or.inl (by simpa using k)
    · exact Or.inr ⟨add_pos p q,rfl⟩
  · rintro r y p ⟨t,ht,h|⟨q,rfl⟩⟩
    · exact ⟨r*t,mul_nonneg p.le ht,Or.inl (by simpa [smul_sub,smul_smul] using a.scale p h)⟩
    exact ⟨r*t,(mul_pos p q).le,Or.inr ⟨mul_pos p q,smul_smul _ _ _⟩⟩

theorem extension {P : Set E} (h : Strict P) : ∃ Q, Complete Q ∧ P ⊆ Q := by
  have chain (S : Set (Set E)) (hs : S ⊆ {p | Strict p}) (c : IsChain (· ≤ ·) S)
      (u : Set E) (_ : u ∈ S) : ∃ p ∈ {p | Strict p}, ∀ z ∈ S, z ≤ p := by
    refine ⟨⋃₀ S,⟨?_,?_,?_⟩,fun _ hz => subset_sUnion_of_mem hz⟩
    · rintro ⟨q,hq,hz⟩
      exact (show Strict q from hs hq).no hz
    · rintro x y ⟨q,hq,hx⟩ ⟨r,hr,hy⟩
      rcases c.total hq hr with b|b
      · exact ⟨r,hr,(show Strict r from hs hr).add (b hx) hy⟩
      exact ⟨q,hq,(show Strict q from hs hq).add hx (b hy)⟩
    rintro a x pa ⟨q,hq,hx⟩
    exact ⟨q,hq,(show Strict q from hs hq).scale pa hx⟩
  obtain ⟨Q,b,hq,m⟩ := zorn_le_nonempty₀ {p | Strict p} chain P h
  refine ⟨Q,⟨hq,fun x hx => or_iff_not_imp_right.mpr fun n => ?_⟩,b⟩
  obtain ⟨R,r,hr,g⟩ := extend hq hx n
  exact m (y:=R) r hr g

def cone {J : Type*} (v : J → E) : Set E :=
  {x | ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (i : F → J) (a : F → ℝ),
    (∀ j, 0 < a j) ∧ ∑ j, a j • v (i j) = x}

theorem alternative {J : Type*} (v : J → E) :
    0 ∈ cone v ↔ ∀ Q : Set E, Complete Q → ∃ j, v j ∉ Q := by
  classical
  constructor
  · rintro ⟨F,hf,hn,i,a,p,e⟩ Q hq
    by_contra! bad
    have s (T : Finset F) (ne : T.Nonempty) : ∑ j ∈ T, a j • v (i j) ∈ Q := by
      induction T using Finset.induction_on with
      | empty => exact False.elim (Finset.not_nonempty_empty ne)
      | @insert x S xS ih =>
        rw [Finset.sum_insert xS]
        have z := hq.1.scale (p x) (bad (i x))
        by_cases n : S.Nonempty
        · exact hq.1.add z (ih n)
        simpa [Finset.not_nonempty_iff_eq_empty.mp n] using z
    exact hq.1.no (e ▸ s _ Finset.univ_nonempty)
  intro h
  by_contra b
  have p : Strict (cone v) := by
    refine ⟨b,?_,?_⟩
    · rintro _ _ ⟨F,_,_,i,a,p,rfl⟩ ⟨G,_,_,j,b,q,rfl⟩
      refine ⟨F ⊕ G,inferInstance,inferInstance,Sum.elim i j,Sum.elim a b,?_,?_⟩
      · exact fun t => Sum.rec p q t
      simp [Fintype.sum_sum_type]
    rintro r _ hr ⟨F,hf,hn,i,a,p,rfl⟩
    exact ⟨F,hf,hn,i,fun j => r*a j,fun j => mul_pos hr (p j),by simp [Finset.smul_sum,mul_smul]⟩
  obtain ⟨Q,q,k⟩ := extension p
  obtain ⟨j,t⟩ := h Q q
  exact t (k ⟨Unit,inferInstance,inferInstance,fun _ => j,fun _ => 1,fun _ => one_pos,by simp⟩)

end FlagOrder
