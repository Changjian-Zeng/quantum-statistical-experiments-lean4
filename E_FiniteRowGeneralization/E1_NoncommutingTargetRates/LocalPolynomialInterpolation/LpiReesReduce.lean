import LpiReesLoss

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

theorem rees_reduce (s : Finset σ) (g : ι → MvPolynomial σ ℂ) (e : ℕ) :
    ∃ (A : ℝ) (B : ℕ) (w : ReesVar σ ι → ℕ), 1 ≤ A ∧
    ∀ (n D K : ℕ) (q : Poly), reesShape s e n D q → (∀ a ∈ q.support, reesT a = 0) →
    ∀ p : Poly, reesShape s e n D p → aeval (ReesSub g) p = aeval (ReesSub g) q →
    (∀ a ∈ p.support, D + B * reesT a ≤ reesX s a + K) →
      ∃ f : Poly, reesShape s e n D f ∧ aeval (ReesSub g) f = aeval (ReesSub g) q ∧
        (∀ a ∈ f.support, reesT a = 0 ∧ D ≤ reesX s a + K) ∧
        Mass (Scale 1) f ≤ Mass (fun a => A ^ Finsupp.weight w a) p := by
  classical
  let block : σ ⊕ ι → Fin 3 := Sum.elim (fun i => if i ∈ s then 0 else 1) (fun _ => 2)
  let E := Fintype.equivFin (σ ⊕ ι)
  let key (i : σ ⊕ ι) := toLex (block i, E i)
  have hin : Function.Injective key := by
    intro i j h
    exact E.injective (congrArg Prod.snd (toLex.injective h))
  let : LinearOrder (σ ⊕ ι) := LinearOrder.lift' key hin
  obtain ⟨A,B,w,hA,hw,ht⟩ := rees_table s g e
  have hA' : 0 < A := zero_lt_one.trans_le hA
  let u := fun a : Mono => A ^ Finsupp.weight w a
  refine ⟨A,B,w,hA,?_⟩
  intro n D K q hq hfree p
  induction p using (InvImage.wf (fun p : Poly => lex.toSyn (lex.degree p)) lex.wellFoundedLT_syn).induction with
  | h p ih =>
    intro hp he hx
    by_cases hp' : ∀ a ∈ p.support, reesT a = 0
    · refine ⟨p,hp,he,fun a ha => ⟨hp' a ha,?_⟩,mass_mono p ?_⟩
      · exact (Nat.le_add_right _ _).trans (hx _ ha)
      · intro a _
        simp only [one_pow]
        exact one_le_pow₀ hA
    obtain ⟨hne,hn,hd⟩ := rees_degree_diff hp' hfree
    obtain ⟨d,f,hd',hf,hB,hm⟩ := ht (p-q) n D (rees_shape_sub hp hq)
      (by rw [map_sub,he,sub_self]) hn
    rw [hd] at hd'
    obtain ⟨r,hr⟩ := exists_add_of_le hd'
    have hr' : r+d = lex.degree p := by rw [hr,add_comm]
    let z := lex.leadingCoeff p
    have ha : r+d ∈ p.support := hr'.symm ▸ lex.degree_mem_support hne
    have hf' : d ∈ f.support := hf.1 ▸ lex.degree_mem_support hf.2.1.ne_zero
    obtain ⟨m,J,hfsh⟩ := hf.2.2.2
    have hrem := rees_shape_step hp hfsh ha hf' z
    have hrem' : aeval (ReesSub g) (p-monomial r z*f) = aeval (ReesSub g) q := by
      rw [map_sub,map_mul,hf.2.2.1,mul_zero,sub_zero,he]
    have hx' := rees_X_step hf ha hB hx z
    have hm' : Mass u (p-monomial r z*f) ≤ Mass u p := by
      have h := shift_estimate le_rfl hA hw p f (0:Poly) d r z ha
        (by rw [hr']; rfl) hm
      simp only [mul_zero,support_zero,sum_empty,add_zero] at h
      exact le_of_mul_le_mul_left h hA'
    by_cases hz : p-monomial r z*f = 0
    · rw [hz] at hrem hrem'
      exact ⟨0,hrem,hrem',by simp,by
        simp only [support_zero,sum_empty]
        exact mass_nonneg (u := u) (fun _ => pow_nonneg hA'.le _) p⟩
    obtain ⟨v,hv,hv',hxv,hb⟩ := ih _ (lower_pivot hne hf.2.1 hf.1 hr' hz) hrem hrem' hx'
    exact ⟨v,hv,hv',hxv,hb.trans hm'⟩

end LocalPolynomialInterpolation
