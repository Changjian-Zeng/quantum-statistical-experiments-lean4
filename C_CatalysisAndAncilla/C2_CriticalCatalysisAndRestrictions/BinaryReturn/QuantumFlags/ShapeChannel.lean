import QuantumFlags.Subsample

noncomputable section
namespace QuantumFlags

/-- On positive flow, select distinct source positions. On zero flow,
there is no need to provide an injection or a probability distribution. -/
theorem fiber_cut (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p g : ℝ) (hp : 0 < p) (hg : 0 ≤ g)
    (fit : Fintype.card A < Fintype.card B → g = 0) :
    ∃ K : (A → Fin 4) → (B → Fin 4) → ℝ, (∀ x y, 0 ≤ K x y) ∧
    (∀ x, ∑ y, K x y = g / p) ∧
    ∀ a : Fin 4 → ℝ, ∑ i, a i = 1 → ∀ y,
      ∑ x, (p * ∏ j, a (x j)) * K x y = g * ∏ j, a (y j) := by
  by_cases z : g = 0
  · exact ⟨fun _ _ => 0, by simp [z]⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (le_of_not_gt (mt fit z))
  refine ⟨fun x y => g / p * (if (fun i => x (e i)) = y then 1 else 0), ?_, ?_, ?_⟩
  · intro x y
    apply mul_nonneg (div_nonneg hg hp.le)
    split <;> norm_num
  · intro x
    simp
  · intro a ha y
    rw [← subsample e a ha y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp

/-- A coupling of finite shapes lifts to a single stochastic channel,
independently of the common letter law. -/
theorem shape_channel {S T : Type} [Fintype S] [Fintype T]
    (A : S → Type) (B : T → Type) [∀ s, Fintype (A s)] [∀ t, Fintype (B t)]
    [∀ s, DecidableEq (A s)] [∀ t, DecidableEq (B t)]
    (p : S → ℝ) (q : T → ℝ) (g : S → T → ℝ)
    (hp : ∀ s, 0 < p s) (hg : ∀ s t, 0 ≤ g s t)
    (fit : ∀ s t, Fintype.card (A s) < Fintype.card (B t) → g s t = 0)
    (src : ∀ s, ∑ t, g s t = p s) (tgt : ∀ t, ∑ s, g s t = q t) :
    ∃ K : (Σ s, A s → Fin 4) → (Σ t, B t → Fin 4) → ℝ,
    (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ a : Fin 4 → ℝ, ∑ i, a i = 1 → ∀ y,
      ∑ x, (p x.1 * ∏ j, a (x.2 j)) * K x y = q y.1 * ∏ j, a (y.2 j) := by
  classical
  choose k nn row act using
    fun s t => fiber_cut (A s) (B t) (p s) (g s t) (hp s) (hg s t) (fit s t)
  refine ⟨fun x y => k x.1 y.1 x.2 y.2, fun x y => nn x.1 y.1 x.2 y.2, ?_, ?_⟩
  · rintro ⟨s,x⟩
    rw [Fintype.sum_sigma]
    simp only [row, ← Finset.sum_div, src, div_self (hp s).ne']
  · intro a ha
    rintro ⟨t,y⟩
    rw [Fintype.sum_sigma]
    simp only [act _ _ a ha, ← Finset.sum_mul, tgt]

end QuantumFlags
