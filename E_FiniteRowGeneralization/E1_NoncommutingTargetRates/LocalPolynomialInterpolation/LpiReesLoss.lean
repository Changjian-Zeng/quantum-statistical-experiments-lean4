import LpiReesTable

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ
variable [LinearOrder (σ ⊕ ι)]

omit [Fintype σ] [Fintype ι] in
theorem rees_T_mono {a b : Mono} (h : toLex a ≤ toLex b) : reesT a ≤ reesT b := by
  rcases h.eq_or_lt with he|hl
  · exact (congrArg reesT (toLex.injective he)).le
  exact (rees_lex hl).elim (fun h => h.le) (fun h => h.1.le)

theorem rees_X_mono {s : Finset σ} {e n D : ℕ} {p : Poly} {a b : Mono}
    (hp : reesShape s e n D p) (ha : a ∈ p.support) (hb : b ∈ p.support)
    (h : toLex a ≤ toLex b) (B : ℕ) (hx : reesX s b ≤ B) :
    reesX s b + B * reesT a ≤ reesX s a + B * reesT b := by
  rcases h.eq_or_lt with he|hl
  · rw [toLex.injective he]
  rcases rees_lex hl with ht|⟨ht,hz⟩
  · have h' := Nat.mul_le_mul_left B (show reesT a + 1 ≤ reesT b from ht)
    rw [mul_add,mul_one] at h'
    omega
  obtain ⟨hva,hda,hla⟩ := hp a ha
  obtain ⟨hvb,hdb,hlb⟩ := hp b hb
  unfold reesLevel at hla hlb
  have hu : reesU a = reesU b := by omega
  unfold reesDegree at hda hdb
  unfold reesValid at hva hvb
  rw [ht]
  rw [hu] at hda
  omega

theorem rees_X_step {s : Finset σ} {e B D K : ℕ} {g : ι → MvPolynomial σ ℂ}
    {p f : Poly} {r d : Mono} (h : reesRule s g e d f)
    (hr : r+d ∈ p.support) (hx : reesX s d ≤ B)
    (hp : ∀ a ∈ p.support, D + B * reesT a ≤ reesX s a + K) (z : ℂ) :
    ∀ a ∈ (p-monomial r z*f).support, D + B * reesT a ≤ reesX s a + K := by
  classical
  intro a ha
  rcases mem_union.mp (MvPolynomial.support_sub _ _ _ ha) with ha|ha
  · exact hp a ha
  obtain ⟨b,hb,rfl⟩ := rees_mem_shift ha
  obtain ⟨rfl,hm,_,n,L,hh⟩ := h
  have ho := rees_X_mono hh hb (lex.degree_mem_support hm.ne_zero) (lex_le_iff.mp (le_degree hb)) B hx
  specialize hp _ hr
  rw [(rees_add s e r _).1] at hp ⊢
  simp only [reesT,Finsupp.add_apply,mul_add] at hp ho ⊢
  omega

theorem rees_degree_diff {p q : Poly}
    (hp : ¬ ∀ a ∈ p.support, reesT a = 0)
    (hq : ∀ a ∈ q.support, reesT a = 0) :
    p ≠ 0 ∧ p-q ≠ 0 ∧ lex.degree (p-q) = lex.degree p := by
  have hn : p ≠ 0 := fun he => hp (by simp [he])
  have hd : p-q ≠ 0 := sub_ne_zero.mpr fun he => hp (he.symm ▸ hq)
  refine ⟨hn,hd,degree_sub_of_lt ?_⟩
  apply lt_of_not_ge
  intro h
  apply hp
  intro a ha
  have hl := rees_T_mono (lex_le_iff.mp ((le_degree ha).trans h))
  have ht : reesT (lex.degree q) = 0 := by
    by_cases hz : q = 0
    · rw [hz,degree_zero]; rfl
    exact hq _ (lex.degree_mem_support hz)
  omega

end LocalPolynomialInterpolation
