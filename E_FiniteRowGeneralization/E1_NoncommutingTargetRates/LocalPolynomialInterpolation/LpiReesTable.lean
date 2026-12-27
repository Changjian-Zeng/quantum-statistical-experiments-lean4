import LpiReesShape

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ
variable [LinearOrder (σ ⊕ ι)]

def reesRule (s : Finset σ) (g : ι → MvPolynomial σ ℂ) (e : ℕ) (d : Mono) (p : Poly) : Prop :=
  lex.degree p = d ∧ lex.Monic p ∧ aeval (ReesSub g) p = 0 ∧
    ∃ n D, reesShape s e n D p

theorem rees_pivots (s : Finset σ) (g : ι → MvPolynomial σ ℂ) (e : ℕ) :
    ∃ (T : Finset (Mono)) (f : (Mono) → Poly),
      (∀ d ∈ T, reesRule s g e d (f d)) ∧
      ∀ (p : Poly) (n D : ℕ), reesShape s e n D p → aeval (ReesSub g) p = 0 →
        p ≠ 0 → ∃ d ∈ T, d ≤ lex.degree p := by
  classical
  let S := {d : Mono | ∃ (p : Poly) (n D : ℕ), reesShape s e n D p ∧ aeval (ReesSub g) p = 0 ∧
    p ≠ 0 ∧ lex.degree p = d}
  obtain ⟨T,hT,h⟩ := finite_divisors S
  have ex (d : Mono) (hd : d ∈ T) : ∃ p : Poly, reesRule s g e d p := by
    obtain ⟨p,n,D,hp,he,hne,rfl⟩ := hT _ hd
    let c := (lex.leadingCoeff p)⁻¹
    have hc : lex.leadingCoeff p ≠ 0 := lex.leadingCoeff_ne_zero_iff.mpr hne
    have hc' : c ≠ 0 := inv_ne_zero hc
    refine ⟨C c * p,?_,?_,?_,n,D,rees_shape_const hp c⟩
    · rw [degree_mul (by simpa using hc') hne,degree_C,zero_add]
    · rw [MonomialOrder.Monic,leadingCoeff_mul,leadingCoeff_C]
      exact inv_mul_cancel₀ hc
    · rw [map_mul,he,mul_zero]
  choose! f hf using ex
  exact ⟨T,f,hf,fun p n D hp he hn => h _ ⟨p,n,D,hp,he,hn,rfl⟩⟩

theorem rees_table (s : Finset σ) (g : ι → MvPolynomial σ ℂ) (e : ℕ) :
    ∃ (A : ℝ) (B : ℕ) (w : ReesVar σ ι → ℕ), 1 ≤ A ∧ (∀ i, 0 < w i) ∧
    ∀ (p : Poly) (n D : ℕ), reesShape s e n D p → aeval (ReesSub g) p = 0 →
      p ≠ 0 → ∃ (d : Mono) (f : Poly), d ≤ lex.degree p ∧
        reesRule s g e d f ∧ reesX s d ≤ B ∧
        A * Mass (fun a => A ^ Finsupp.weight w a) (f - monomial d 1) +
          Mass (Scale 1) (0:Poly) ≤ A * A ^ Finsupp.weight w d := by
  classical
  obtain ⟨T,f,hf,hT⟩ := rees_pivots s g e
  let t (d : Mono) := f d - monomial d 1
  obtain ⟨w,hw,hw'⟩ := lex_weights (T.biUnion fun d => (t d).support)
  let m (d : Mono) := Mass (Scale 1) (t d)
  obtain ⟨M,hM⟩ := (T.finite_toSet.image m).bddAbove
  let A := max 1 M
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A,T.sup (reesX s),w,hA,hw,?_⟩
  intro p n D hp he hn
  obtain ⟨d,hd,hd'⟩ := hT p n D hp he hn
  have h := hf d hd
  refine ⟨d,f d,hd',h,le_sup (f := reesX s) hd,?_⟩
  let u (a : Mono) := A ^ Finsupp.weight w a
  have ht : A * Mass u (t d) ≤ m d * u d := by
    unfold m
    dsimp only
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun a ha => ?_
    have lt := hw' a (mem_biUnion.mpr ⟨d,hd,ha⟩) d (tail_lex h.1 h.2.1 a ha)
    rw [one_pow,mul_one,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold u
    rw [← pow_succ']
    exact pow_le_pow_right₀ hA lt
  simp only [support_zero,sum_empty,add_zero]
  exact ht.trans (mul_le_mul_of_nonneg_right ((hM (Set.mem_image_of_mem m hd)).trans
    (le_max_right _ _)) (pow_nonneg (by linarith) _))

end LocalPolynomialInterpolation
