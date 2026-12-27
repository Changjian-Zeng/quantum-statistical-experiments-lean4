import ScMass

namespace SymmetricCondition
open Finset MvPolynomial MonomialOrder
variable {σ : Type} [Fintype σ] [LinearOrder σ]
local notation "Poly" => MvPolynomial σ ℂ

theorem pivot_table (I J : Ideal Poly) :
    ∃ (D : Finset (σ →₀ ℕ)) (g G : (σ →₀ ℕ) → Poly),
    (∀ d ∈ D, lex.degree (g d) = d ∧ lex.Monic (g d) ∧ G d ∈ I ∧ g d - G d ∈ J) ∧
    ∀ p ∈ I ⊔ J, p ≠ 0 → ∃ d ∈ D, d ≤ lex.degree p := by
  classical
  let S := {d | ∃ p ∈ I ⊔ J, p ≠ 0 ∧ lex.degree p = d}
  obtain ⟨D, hD, h⟩ := finite_divisors S
  have ex : ∀ d ∈ D, ∃ g G : Poly, lex.degree g = d ∧ lex.Monic g ∧ G ∈ I ∧ g - G ∈ J := by
    intro d hd
    obtain ⟨p,hp,hne,rfl⟩ := hD d hd
    let c := (lex.leadingCoeff p)⁻¹
    have hc : lex.leadingCoeff p ≠ 0 := lex.leadingCoeff_ne_zero_iff.mpr hne
    have hc' : c ≠ 0 := inv_ne_zero hc
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp ((I ⊔ J).mul_mem_left (C c) hp)
    refine ⟨C c * p,a,?_,?_,ha,?_⟩
    · rw [degree_mul (by simpa using hc') hne,degree_C,zero_add]
    · rw [MonomialOrder.Monic,leadingCoeff_mul,leadingCoeff_C]
      exact inv_mul_cancel₀ hc
    · rwa [← he, add_sub_cancel_left]
  choose! g G hG using ex
  exact ⟨D,g,G,hG,fun p hp hn => h _ ⟨p,hp,hn,rfl⟩⟩

theorem tail_lex {g : Poly} {d : σ →₀ ℕ}
    (hd : lex.degree g = d) (hg : lex.Monic g) :
    ∀ a ∈ (g - monomial d 1).support, toLex a < toLex d := by
  classical
  subst d
  intro a ha
  have hn : a ≠ lex.degree g := by
    intro he
    simp [he,mem_support_iff,coeff_monomial,hg.coeff_degree] at ha
  have hg' : a ∈ g.support := by
    simpa [mem_support_iff,coeff_monomial,Ne.symm hn] using ha
  exact lt_of_le_of_ne (lex_le_iff.mp (le_degree hg')) (fun he => hn (toLex.injective he))

theorem weighted_table (I J : Ideal Poly) (B : ℝ) (hb : 1 ≤ B) :
    ∃ (A : ℝ) (w : σ → ℕ), B ≤ A ∧ (∀ i, 0 < w i) ∧
    ∀ p ∈ I ⊔ J, p ≠ 0 → ∃ (d : σ →₀ ℕ) (g G : Poly),
      d ≤ lex.degree p ∧ lex.degree g = d ∧ lex.Monic g ∧ G ∈ I ∧ g - G ∈ J ∧
      A * Mass (fun a => A ^ Finsupp.weight w a) (g - monomial d 1) +
        Mass (Scale B) G ≤ A * A ^ Finsupp.weight w d := by
  classical
  obtain ⟨D,g,G,hg,hD⟩ := pivot_table I J
  let t (d : σ →₀ ℕ) := g d - monomial d 1
  obtain ⟨w,hw,hw'⟩ := lex_weights (D.biUnion fun d => (t d).support)
  let f (d : σ →₀ ℕ) := Mass (Scale 1) (t d) + Mass (Scale B) (G d)
  obtain ⟨M,hM⟩ := (D.finite_toSet.image f).bddAbove
  let A := max B M
  have hA : 1 ≤ A := hb.trans (le_max_left _ _)
  have hA' : 0 ≤ A := by linarith
  refine ⟨A,w,le_max_left _ _,hw,?_⟩
  intro p hp hn
  obtain ⟨d,hd,hd'⟩ := hD p hp hn
  obtain ⟨he,hm,hgI,hgJ⟩ := hg d hd
  refine ⟨d,g d,G d,hd',he,hm,hgI,hgJ,?_⟩
  let u (a : σ →₀ ℕ) := A ^ Finsupp.weight w a
  have ht : A * Mass u (t d) ≤ Mass (Scale 1) (t d) * u d := by
    dsimp only
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun a ha => ?_
    have lt := hw' a (mem_biUnion.mpr ⟨d,hd,ha⟩) d (tail_lex he hm a ha)
    rw [one_pow,mul_one,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold u
    rw [← pow_succ']
    exact pow_le_pow_right₀ hA lt
  have hG : Mass (Scale B) (G d) ≤ Mass (Scale B) (G d) * u d :=
    le_mul_of_one_le_right (mass_nonneg (scale_nn (by linarith)) _) (one_le_pow₀ hA)
  refine (add_le_add ht hG).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((hM (Set.mem_image_of_mem f hd)).trans (le_max_right _ _))
    (pow_nonneg hA' _)

end SymmetricCondition
