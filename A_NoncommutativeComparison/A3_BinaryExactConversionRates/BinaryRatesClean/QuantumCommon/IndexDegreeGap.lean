import QuantumCommon.IndexDegreeWord

/-! A joint path detects a uniformly heavy letter against a family with
at least one light row at every letter. -/
noncomputable section
namespace QuantumCommon
open Real
open scoped Classical
variable {τ I : Type} [Fintype τ] [Nonempty τ] [Fintype I] {H L : ℝ}

private theorem indexDegree_half_card :
    (Fintype.card τ : ℝ) * (1 / (2 * (Fintype.card τ : ℝ))) = 1 / 2 := by
  have hp : (Fintype.card τ : ℝ) ≠ 0 := by positivity
  field_simp

private theorem indexDegree_light (r : τ) (y : τ → ℝ) (hy : ∀ t, 0 < y t)
    (hH : 0 < H) (hL : 0 < L) (hb : ∀ t, y t ≤ H) (hc : ∃ t, y t ≤ L) :
    y r * exp (∑ t, 1 / (2 * (Fintype.card τ : ℝ)) * log (y t / y r)) ≤
      H * (L/H) ^ (1 / (2 * (Fintype.card τ : ℝ))) := by
  let a := 1 / (2 * (Fintype.card τ : ℝ))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨u,hu⟩ := hc
  have he : (∑ t, (log (y t) - log H)) ≤ log L - log H := by
    calc
      _ ≤ ∑ t : τ, if t = u then log L - log H else 0 := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases ht : t = u
        · rw [ht, ite_eq_left rfl]
          exact sub_le_sub (Real.log_le_log (hy u) hu) le_rfl
        · rw [ite_eq_right ht]
          exact sub_nonpos.mpr (Real.log_le_log (hy t) (hb t))
      _ = _ := by simp
  have hr := Real.log_le_log (hy r) (hb r)
  rw [Real.rpow_def_of_pos (div_pos hL hH), ← Real.log_le_log_iff
    (mul_pos (hy r) (Real.exp_pos _)) (mul_pos hH (Real.exp_pos _)),
    Real.log_mul (hy r).ne' (Real.exp_pos _).ne',
    Real.log_mul hH.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_div hL.ne' hH.ne']
  have hg : (∑ t, a * log (y t / y r)) =
      a * (∑ t, (log (y t) - log H)) + (1 / 2) * (log H - log (y r)) := by
    have hn (z : ℝ) : (1/2) * z = ∑ _ : τ, a * z := by
      unfold a
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, indexDegree_half_card]
    rw [hn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Real.log_div (hy t).ne' (hy r).ne']
    unfold a
    ring
  change log (y r) + (∑ t, a * log (y t / y r)) ≤ log H + (log L - log H) * a
  rw [hg]
  linarith [mul_le_mul_of_nonneg_left he ha.le]

theorem indexDegree_gap [DecidableEq I] {x y : τ → I → ℝ} (r : τ)
    (hx : ∀ t i, 0 < x t i) (hy : ∀ t i, 0 < y t i) (hH : 0 < H) (hL : 0 < L)
    (ha : ∃ i, ∀ t, x t i = H) (hb : ∀ t i, y t i ≤ H) (hc : ∀ i, ∃ t, y t i ≤ L) :
    ∃ l M N, IndexPath (fun t => diagLaw (x t)) r l M ∧ IndexPath (fun t => diagLaw (y t)) r l N ∧
      H ≤ M.trace.re ∧ N.trace.re ≤
        (Fintype.card I : ℝ) * H * (L/H) ^ (1 / (2 * (Fintype.card τ : ℝ))) := by
  let a := 1 / (2 * (Fintype.card τ : ℝ))
  let s := fun _ : τ => a
  have hs : ∑ t, s t < 1 := by
    unfold s a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, indexDegree_half_card]
    norm_num
  obtain ⟨l,hl⟩ := indexDegree_word_of_sum r s (fun _ => by unfold s a; positivity) hs
  obtain ⟨M,hM,eM⟩ := hl x hx
  obtain ⟨N,hN,eN⟩ := hl y hy
  refine ⟨l,M,N,hM,hN,?_,?_⟩
  · obtain ⟨i,hi⟩ := ha
    rw [eM,indexDiagReading]
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => (mul_pos (hx r j) (Real.exp_pos _)).le) (Finset.mem_univ i))
    simp [hi,div_self hH.ne']
  · rw [eN,indexDiagReading,mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => indexDegree_light r (fun t => y t i)
      (fun t => hy t i) hH hL (fun t => hb t i) (hc i)

end QuantumCommon
