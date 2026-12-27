import LpiReesBase

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

theorem rees_shape_sum {α : Type} {t : Finset α} {s : Finset σ} {e n D : ℕ} {p : α → Poly}
    (h : ∀ i ∈ t, reesShape s e n D (p i)) : reesShape s e n D (∑ i ∈ t, p i) := by
  classical
  intro d hd
  obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hd)
  exact h i hi d hdi

theorem rees_shape_sub {s : Finset σ} {e n D : ℕ} {p q : Poly}
    (hp : reesShape s e n D p) (hq : reesShape s e n D q) : reesShape s e n D (p-q) := by
  classical
  intro d hd
  exact (mem_union.mp (MvPolynomial.support_sub _ p q hd)).elim (hp d) (hq d)

omit [Fintype σ] [Fintype ι] in
theorem rees_mem_shift {a d : Mono} {z : ℂ} {p : Poly}
    (ha : a ∈ (monomial d z * p).support) :
    ∃ b ∈ p.support, d+b = a := by
  classical
  obtain ⟨d',hd',b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
  rw [mem_singleton.mp (support_monomial_subset hd')]
  exact ⟨b,hb,rfl⟩

theorem rees_shape_const {s : Finset σ} {e n D : ℕ} {p : Poly}
    (hp : reesShape s e n D p) (c : ℂ) : reesShape s e n D (C c * p) := by
  rw [← monomial_zero']
  intro a ha
  obtain ⟨b,hb,rfl⟩ := rees_mem_shift ha
  rw [zero_add]
  exact hp b hb

theorem rees_shape_step {s : Finset σ} {e n m D J : ℕ} {p q : Poly} {r d : Mono}
    (hp : reesShape s e n D p) (hq : reesShape s e m J q)
    (ha : r+d ∈ p.support) (hd : d ∈ q.support) (z : ℂ) :
    reesShape s e n D (p-monomial r z*q) := by
  refine rees_shape_sub hp ?_
  intro a h
  obtain ⟨b,hb,rfl⟩ := rees_mem_shift h
  obtain ⟨hb,hb',hh⟩ := hq b hb
  obtain ⟨hd,hd',hj⟩ := hq d hd
  obtain ⟨ha,ha',hi⟩ := hp _ ha
  rw [(rees_add s e r d).2.1] at ha'
  rw [(rees_add s e r d).2.2] at hi
  rw [(rees_add s e r b).2.1,(rees_add s e r b).2.2,hb',hh,← hd',← hj]
  exact ⟨rees_valid_shift s r b d ha hb hd,ha',hi⟩

end LocalPolynomialInterpolation
