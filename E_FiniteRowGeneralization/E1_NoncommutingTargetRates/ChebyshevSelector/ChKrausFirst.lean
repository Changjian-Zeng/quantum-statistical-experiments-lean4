import ChKrausSeries

namespace ChebyshevSelector
open Polynomial Finset
variable {D : Type} [DecidableEq D] {d k : ℕ} {f g : Finset D → ℝ}

theorem unit_direction {I : Type} [Fintype I] (r : I → ℝ) (t : ℝ)
    (ht : ∑ i, (r i)^2 = t^2) :
    ∃ g : I → ℝ, (∀ i, r i = g i * t) ∧ (∑ i, g i * r i = t) ∧
      ((∑ i, (g i)^2 = 1) ∨ ∀ i, g i = 0) := by
  by_cases he : t = 0
  · subst t
    have hh := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (r i))).mp
      (show ∑ i, (r i)^2 = 0 by simpa using ht)
    exact ⟨fun _ => 0,fun i => by simpa using hh i (mem_univ i),by simp,.inr fun _ => rfl⟩
  refine ⟨fun i => r i/t,fun i => (div_mul_cancel₀ _ he).symm,?_,.inl ?_⟩
  · calc
      _ = ∑ i, (r i)^2/t := Finset.sum_congr rfl fun _ _ => by ring
      _ = t := by rw [← sum_div,ht,sq,mul_div_cancel_right₀ _ he]
  · simp only [div_pow,← sum_div,ht,div_self (pow_ne_zero 2 he)]

theorem projection_identity {I : Type} [Fintype I] (g r : I → ℝ)
    (h : (∑ i, (g i)^2 = 1) ∨ ∀ i, g i = 0) (q : ℝ) (hq : q = ∑ i, g i * r i) :
    q^2 + (∑ i, (r i - g i * q)^2) = ∑ i, (r i)^2 := by
  rcases h with h | h
  · have he : (∑ i, (r i - g i * q)^2) =
        (∑ i, (r i)^2) + (∑ i, (g i)^2)*q^2 - 2*(∑ i, g i * r i)*q := by
      rw [sum_mul,mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he,h,← hq]
    ring
  · simp [h] at hq ⊢
    simp [hq]

theorem Squares.first (hf : Squares d f) :
    ∃ N : ℕ, ∃ r : Fin (N+1) → Finset D → ℝ,
      (∀ i, Low d (r i)) ∧ (∀ A, ∑ i, (r i A)^2 = f A) ∧
      r 0 ∅ = Real.sqrt (f ∅) ∧ ∀ i : Fin N, r i.succ ∅ = 0 := by
  obtain ⟨I,hI,r,hr,he⟩ := hf
  have hh : 0 ≤ f ∅ := (he ∅) ▸ Finset.sum_nonneg (fun i _ => sq_nonneg (r i ∅))
  obtain ⟨g,hg,hq,hg'⟩ := unit_direction (fun i => r i ∅) (Real.sqrt (f ∅))
    ((he ∅).trans (Real.sq_sqrt hh).symm)
  let q := fun A => ∑ i, g i * r i A
  have hp : Low d q := Low.sum univ (fun i A => g i * r i A) (fun i _ => (hr i).scale _)
  let v := fun i A => r i A - g i * q A
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,Fin.cons q (v ∘ e),?_,?_,hq,?_⟩
  · rw [Fin.forall_fin_succ]
    refine ⟨hp,fun i => ?_⟩
    rw [Fin.cons_succ]
    exact (hr (e i)).sub (hp.scale _)
  · intro A
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
    rw [e.sum_comp (fun i => (v i A)^2)]
    exact (projection_identity g (fun i => r i A) hg' (q A) rfl).trans (he A)
  · intro i
    simp only [Fin.cons_succ,Function.comp_apply,v]
    exact sub_eq_zero.mpr ((hg (e i)).trans (congrArg (g (e i) * ·) hq.symm))

variable [Fintype D]

theorem mode_columns (s : ℝ) (z : ℝ[X])
    (hz : ∀ t ∈ Set.Icc s (s + Fintype.card D), 0 ≤ z.eval t) :
    ∃ N : ℕ, ∃ r : Fin (N+1) → Finset D → ℝ,
      (∀ i, Low z.natDegree (r i)) ∧ (∀ A, ∑ i, (r i A)^2 = z.eval (s + A.card)) ∧
      r 0 ∅ = Real.sqrt (z.eval s) ∧ ∀ i : Fin N, r i.succ ∅ = 0 := by
  simpa only [card_empty,Nat.cast_zero,add_zero] using (squares_eval (D := D) s z hz).first

end ChebyshevSelector
