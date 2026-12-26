import QuantumFlags.ShapeChannel
import QuantumFlags.PackedInput
import QuantumFlags.MaskCoupling
import QuantumFlags.SourceCopies
import QuantumFlags.PrepareChannel

noncomputable section
namespace QuantumFlags
open Matrix

theorem transport_kernel {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (e : A ≃ C) (f : B ≃ D) (k : A → B → ℝ) (p : C → ℝ) (q : D → ℝ)
    (act : ∀ y, ∑ x, p (e x) * k x y = q (f y)) (z : D) :
    (∑ x, p x * k (e.symm x) (f.symm z)) = q z := by
  rw [← e.sum_comp]
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using act (f.symm z)

abbrev SeenWord := (Fin 14 → Fin 4) × (Fin 28 → Fin 5)
abbrev MadeWord := Fin 29 → Fin 5

/-- The same randomization works for every letter distribution. -/
theorem thin_words :
    ∃ K : SeenWord → MadeWord → ℝ,
    (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ a : Fin 4 → ℝ, ∑ i, a i = 1 → ∀ y,
      (∑ x, jointLaw (wordLaw 14 a) (wordLaw 28 (sourceWeight a)) x * K x y) =
      wordLaw 29 (labelLaw a) y := by
  obtain ⟨g, hg, fit, src, tgt⟩ := mask_coupling
  obtain ⟨k, nn, row, act⟩ := shape_channel
    (fun s : Finset (Fin 28) => Fin 14 ⊕ ↥s) (fun t : Finset (Fin 29) => ↥t)
    (fun s => (4/15 : ℝ)^s.card * (11/15 : ℝ)^(28-s.card))
    (fun t => (11/15 : ℝ)^t.card * (4/15 : ℝ)^(29-t.card))
    g (fun s => by positivity) hg (fun s t h => fit s t (by simpa using h)) src tgt
  refine ⟨fun x y => k (packedInput.symm x) ((maskWord 29).symm y), fun _ _ => nn _ _, ?_, ?_⟩
  · intro x
    rw [(maskWord 29).symm.sum_comp]
    exact row _
  · intro a ha
    apply transport_kernel packedInput (maskWord 29) k
    rintro ⟨t,v⟩
    rw [packed_output_law]
    refine Eq.trans ?_ (act a ha ⟨t,v⟩)
    refine Finset.sum_congr rfl ?_
    rintro ⟨s,w⟩ _
    rw [packed_input_law]

/-- A finite family of Kraus operators realizes the strict block gain,
with the same operators for both hypotheses. -/
theorem forward_block :
    CommonChannel (wordMatrix 28 sourceLeft) (wordMatrix 28 sourceRight)
      (wordMatrix 29 (target P)) (wordMatrix 29 (target Q)) := by
  obtain ⟨k,hk,row,act⟩ := thin_words
  have post := channel_power 29 prepare_pair
  rw [word_label, word_label] at post
  exact channel_comp (source_copies measure_pair)
    (channel_comp (stochastic_channel _ _ _ _ k hk row (act P P_sum) (act Q Q_sum)) post)

end QuantumFlags
