import CatRates

namespace LinearPreparation

variable {T : Type} [Fintype T] [Nonempty T] [DecidableEq T]

theorem noise_amplify (q : T → T → ℝ) (hp : ∀ i j, 0 < q i j)
    (hs : ∀ i, ∑ j, q i j = 1)
    (hb : ∀ i j, i ≠ j → ∀ a, q i a * q j a ≤ (1 / (2 * (Fintype.card T : ℝ))) ^ 2)
    (l : ℕ) :
    ∃ g : (Fin l → T) → T, (∀ i, ∑ x : Fin l → T, (∏ t, q i (x t)) = 1) ∧
      (∀ i, (∑ x : Fin l → T, if g x = i then 0 else ∏ t, q i (x t)) ≤ (1 / 2 : ℝ)^l) := by
  let p := fun (x : Fin l → T) (i : T) => ∏ t, q i (x t)
  choose g _ hg using fun x => Finset.exists_max_image Finset.univ (p x) Finset.univ_nonempty
  refine ⟨g, ?_, ?_⟩
  · intro i
    rw [← Fintype.prod_sum (fun _ : Fin l => q i)]
    simp [hs]
  intro i
  let c := 1 / (2 * (Fintype.card T : ℝ))
  have hcard : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 ≤ c := by unfold c; positivity
  have bound (x : Fin l → T) (hx : g x ≠ i) : p x i ≤ c^l := by
    have hpi : 0 ≤ p x i := Finset.prod_nonneg (fun t _ => (hp _ _).le)
    apply (sq_le_sq₀ hpi (pow_nonneg hc l)).mp
    calc
      p x i ^ 2 ≤ p x i * p x (g x) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hg x i (Finset.mem_univ i)) hpi
      _ = ∏ t, q i (x t) * q (g x) (x t) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ _ : Fin l, c^2 := Finset.prod_le_prod₀
        (fun t _ => mul_nonneg (hp _ _).le (hp _ _).le) (fun t _ => hb i (g x) hx.symm (x t))
      _ = (c^l)^2 := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_right_comm]
  calc
    _ ≤ ∑ _ : Fin l → T, c^l := by
      apply Finset.sum_le_sum
      intro x _
      split
      · exact pow_nonneg hc l
      · exact bound x ‹_›
    _ = (1 / 2 : ℝ)^l := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,← mul_pow]
      congr 1
      unfold c
      field_simp

end LinearPreparation
