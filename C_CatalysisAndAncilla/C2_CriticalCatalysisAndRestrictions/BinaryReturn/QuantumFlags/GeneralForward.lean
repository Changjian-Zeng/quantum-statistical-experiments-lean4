import QuantumFlags.ForwardBlock
import QuantumFlags.BlockLengths

/-! A coupling of occupied positions with enough letters for each output
gives an exact common channel at any even input length. -/
noncomputable section
namespace QuantumFlags
open Matrix

private def splitLetters (m n : ℕ) :
    (Σ s : Finset (Fin n), ((Fin m ⊕ ↥s) → Fin 4)) ≃
    ((Fin m → Fin 4) × (Σ s : Finset (Fin n), (↥s → Fin 4))) where
  toFun w := (fun i => w.2 (.inl i), ⟨w.1, fun i => w.2 (.inr i)⟩)
  invFun w := ⟨w.2.1, Sum.elim w.1 w.2.2⟩
  left_inv := by
    rintro ⟨s,v⟩
    apply congrArg (fun u : (Fin m ⊕ ↥s) → Fin 4 =>
      (⟨s,u⟩ : Σ t : Finset (Fin n), ((Fin m ⊕ ↥t) → Fin 4)))
    funext i
    cases i <;> rfl
  right_inv := by
    rintro ⟨x,s,y⟩
    rfl

private def encodeInput (n : ℕ) :
    (Σ s : Finset (Fin (n + n)), ((Fin n ⊕ ↥s) → Fin 4)) ≃
      ((Fin n → Fin 4) × (Fin (n + n) → Fin 5)) :=
  (splitLetters n (n + n)).trans (Equiv.prodCongr (Equiv.refl _) (maskWord (n + n)))

private theorem encode_input_law (n : ℕ) (a : Fin 4 → ℝ) (s : Finset (Fin (n + n)))
    (v : (Fin n ⊕ ↥s) → Fin 4) :
    jointLaw (wordLaw n a) (wordLaw (n + n) (sourceWeight a)) (encodeInput n ⟨s,v⟩) =
      ((4/15 : ℝ)^s.card * (11/15 : ℝ)^(n + n - s.card)) * ∏ j, a (v j) := by
  change wordLaw n a (fun i => v (.inl i)) *
    wordLaw (n + n) (sourceWeight a) (maskWord (n + n) ⟨s, fun i => v (.inr i)⟩) = _
  rw [source_law, mask_probability, show (1 : ℝ) - 4/15 = 11/15 by norm_num,
    Fintype.prod_sum_type, mul_left_comm]
  rfl

private theorem encode_output_law (m : ℕ) (a : Fin 4 → ℝ) (s : Finset (Fin m)) (v : ↥s → Fin 4) :
    wordLaw m (labelLaw a) (maskWord m ⟨s,v⟩) =
      ((11/15 : ℝ)^s.card * (4/15 : ℝ)^(m - s.card)) * ∏ j, a (v j) := by
  rw [target_law, mask_probability, show (1 : ℝ) - 11/15 = 4/15 by norm_num]

/-- The same randomization works for every letter distribution. -/
private theorem thin_coupled (n m : ℕ)
    (g : Finset (Fin (n + n)) → Finset (Fin m) → ℝ)
    (hg : ∀ s t, 0 ≤ g s t)
    (fit : ∀ s t, n + s.card < t.card → g s t = 0)
    (src : ∀ s, ∑ t, g s t = (4/15 : ℝ)^s.card * (11/15 : ℝ)^(n + n - s.card))
    (tgt : ∀ t, ∑ s, g s t = (11/15 : ℝ)^t.card * (4/15 : ℝ)^(m - t.card)) :
    ∃ K : ((Fin n → Fin 4) × (Fin (n + n) → Fin 5)) → (Fin m → Fin 5) → ℝ,
    (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ a : Fin 4 → ℝ, ∑ i, a i = 1 → ∀ y,
      (∑ x, jointLaw (wordLaw n a) (wordLaw (n + n) (sourceWeight a)) x * K x y) =
      wordLaw m (labelLaw a) y := by
  obtain ⟨k, nn, row, act⟩ := shape_channel
    (fun s : Finset (Fin (n + n)) => Fin n ⊕ ↥s) (fun t : Finset (Fin m) => ↥t)
    (fun s => (4/15 : ℝ)^s.card * (11/15 : ℝ)^(n + n - s.card))
    (fun t => (11/15 : ℝ)^t.card * (4/15 : ℝ)^(m - t.card))
    g (fun s => by positivity) hg (fun s t h => fit s t (by simpa using h)) src tgt
  refine ⟨fun x y => k ((encodeInput n).symm x) ((maskWord m).symm y), fun _ _ => nn _ _, ?_, ?_⟩
  · intro x
    rw [(maskWord m).symm.sum_comp]
    exact row _
  · intro a ha
    apply transport_kernel (encodeInput n) (maskWord m) k
    rintro ⟨t,v⟩
    rw [encode_output_law m]
    refine Eq.trans ?_ (act a ha ⟨t,v⟩)
    refine Finset.sum_congr rfl ?_
    rintro ⟨s,w⟩ _
    rw [encode_input_law n]

/-- A finite family of Kraus operators realizes the requested lengths,
with the same operators for both hypotheses. -/
theorem forward_from_masks (n m : ℕ)
    (g : Finset (Fin (n + n)) → Finset (Fin m) → ℝ)
    (hg : ∀ s t, 0 ≤ g s t)
    (fit : ∀ s t, n + s.card < t.card → g s t = 0)
    (src : ∀ s, ∑ t, g s t = (4/15 : ℝ)^s.card * (11/15 : ℝ)^(n + n - s.card))
    (tgt : ∀ t, ∑ s, g s t = (11/15 : ℝ)^t.card * (4/15 : ℝ)^(m - t.card)) :
    CommonChannel (wordMatrix (n + n) sourceLeft) (wordMatrix (n + n) sourceRight)
      (wordMatrix m (target P)) (wordMatrix m (target Q)) := by
  obtain ⟨k,hk,row,act⟩ := thin_coupled n m g hg fit src tgt
  have post := channel_power m prepare_pair
  rw [word_label, word_label] at post
  exact channel_comp (paired_channel n (sourceWeight P) (sourceWeight Q) measure_pair)
    (channel_comp (stochastic_channel _ _ _ _ k hk row (act P P_sum) (act Q Q_sum)) post)

theorem longer_yield {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Copies X Y U V 50 52) (n m : ℕ) (le : m ≤ 52 * (n / 50)) :
    Copies X Y U V n m := by
  have hn : 50 * (n / 50) ≤ n := by omega
  exact channel_comp (drop_suffix tx ty n _ hn)
    (channel_comp (copies_repeat h (n / 50)) (drop_suffix tu tv _ m le))

end QuantumFlags
