import FiniteSelect

noncomputable section

namespace SphereCalculus
open SphereMoments Filter Topology

theorem shift_exact {I : Type*} [DecidableEq I] (f : I → (Unit → ℂ) → ℝ)
    (c : ∀ i, Continuous (f i)) (s : Finset I) (h : s.Nonempty) :
    ∃ g : ℕ → I → (Unit → ℂ) → ℝ,
      (∀ n i, Continuous (g n i)) ∧ (∀ n i w, g n i w ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ w, ∃ i ∈ s, f i w = s.inf' h (fun j => f j w) ∧
        ∀ᶠ n in atTop, ∀ j, g n j w = if j = i then (1 : ℝ) else 0 := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h).elim
  | @insert i s hi ih =>
    by_cases q : s.Nonempty
    · obtain ⟨g, cg, bg, sg⟩ := ih q
      let b (w : Unit → ℂ) := s.inf' q (fun j => f j w)
      have cb : Continuous b := Continuous.finset_inf'_apply q (fun j _ => c j)
      let a (n : ℕ) (w : Unit → ℂ) := min 1 (max 0 ((n : ℝ) * (f i w - b w)))
      have ca (n) : Continuous (a n) :=
        continuous_const.min (continuous_const.max (continuous_const.mul ((c i).sub cb)))
      have ba (n w) : a n w ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      refine ⟨fun n j w => if j = i then 1 - a n w else a n w * g n j w, ?_, ?_, ?_⟩
      · intro n j
        by_cases e : j = i
        · simp only [ite_eq_left e]
          exact continuous_const.sub (ca n)
        · simp only [ite_eq_right e]
          exact (ca n).mul (cg n j)
      · intro n j w
        dsimp only
        split
        · exact ⟨sub_nonneg.mpr (ba n w).2, sub_le_self _ (ba n w).1⟩
        · exact ⟨mul_nonneg (ba n w).1 (bg n j w).1,
            (mul_le_of_le_one_left (bg n j w).1 (ba n w).2).trans (bg n j w).2⟩
      intro w
      rw [Finset.inf'_insert q]
      by_cases e : f i w ≤ b w
      · refine ⟨i, Finset.mem_insert_self _ _, (inf_eq_left.mpr e).symm, ?_⟩
        apply Eventually.of_forall
        intro n j
        have z : a n w = 0 := by
          unfold a
          rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos
            (Nat.cast_nonneg n) (sub_nonpos.mpr e)), min_eq_right zero_le_one]
        simp [z]
      · obtain ⟨k, hk, eq, ev⟩ := sg w
        have ne : i ≠ k := fun p => hi (p.symm ▸ hk)
        have p : 0 < f i w - b w := sub_pos.mpr (lt_of_not_ge e)
        refine ⟨k, Finset.mem_insert_of_mem hk, eq.trans
          (inf_eq_right.mpr (lt_of_not_ge e).le).symm, ?_⟩
        have large : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (f i w - b w) :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually (eventually_ge_atTop 1)
        filter_upwards [ev, large] with n hn hn' j
        have z : a n w = 1 := min_eq_left (hn'.trans (le_max_right _ _))
        by_cases ij : j = i
        · simp [ij, ne, z]
        · simp [ij, z, hn j]
    · have emp := Finset.not_nonempty_iff_eq_empty.mp q
      subst s
      refine ⟨fun _ j _ => if j = i then 1 else 0, fun _ _ => continuous_const, ?_, ?_⟩
      · intro n j w
        dsimp only
        split <;> simp
      · intro w
        exact ⟨i, by simp, (Finset.inf'_singleton _).symm, Eventually.of_forall fun _ _ => rfl⟩

theorem shift_select {I : Type*} [DecidableEq I] (f : I → (Unit → ℂ) → ℝ)
    (c : ∀ i, Continuous (f i)) (s : Finset I) (h : s.Nonempty) :
    ∃ g : ℕ → I → (Unit → ℂ) → ℝ,
      (∀ n i, Continuous (g n i)) ∧ (∀ n i w, g n i w ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ w ∂directions Unit, ∃ i ∈ s, f i w = s.inf' h (fun j => f j w) ∧
        ∀ j ∈ s, Tendsto (fun n => g n j w) atTop (𝓝 (if j = i then (1 : ℝ) else 0)) := by
  obtain ⟨g, cg, bg, sg⟩ := shift_exact f c s h
  refine ⟨g, cg, bg, Eventually.of_forall fun w => ?_⟩
  obtain ⟨i, hi, e, ev⟩ := sg w
  refine ⟨i, hi, e, fun j _ => EventuallyEq.tendsto ?_⟩
  exact ev.mono fun _ hn => hn j

end SphereCalculus

#print axioms SphereCalculus.shift_exact
#print axioms SphereCalculus.shift_select
