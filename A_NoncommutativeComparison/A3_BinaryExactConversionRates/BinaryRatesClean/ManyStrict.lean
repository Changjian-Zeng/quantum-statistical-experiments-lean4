import EquivalentTests

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid SingleSign CongruentForms QCert Real

variable {J : Type} [Fintype J]

theorem finite_margin (d : J → ℝ) (p : ∀ j, 0 < d j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, 2 * δ ≤ d j := by
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  exact ⟨d j / 2, half_pos (p j), fun k => by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hj k (Finset.mem_univ _)⟩

variable {L : Type} [Fintype L] {I : Type*} {v : L → ℝ} {g : Packet L → ℝ}
    {M : I → ∀ W : Packet L, Sq W.D}

theorem many_strict (r : Ordinary v g) (m : ∀ i, Compatible (M i)) (h : FiniteTest v g M)
    (X Y : J → Packet L) (nx : ∀ j, Nonempty (X j).D) (ny : ∀ j, Nonempty (Y j).D)
    (fail : ∀ j, g (Y j) < g (X j)) :
    ∃ i, ∀ j, traceValue (M i) (∑ l, v l) (Y j) < traceValue (M i) (∑ l, v l) (X j) := by
  obtain ⟨δ, p, bound⟩ := finite_margin (fun j => log (g (X j)) - log (g (Y j)))
    (fun j => sub_pos.mpr (log_lt_log (r.pos (Y j) (ny j)) (fail j)))
  let W : J ⊕ J → Packet L := Sum.elim X Y
  have nw : ∀ j, Nonempty (W j).D := by
    rintro (j|j)
    · exact nx j
    · exact ny j
  obtain ⟨i, e⟩ := h _ W nw δ p
  refine ⟨i, fun j => ?_⟩
  have : Nonempty (X j).D := nx j
  have : Nonempty (Y j).D := ny j
  exact strict_log (r.pos (X j) (nx j)) (r.pos (Y j) (ny j))
    (full_positive (m i) (X j) r.degree) (full_positive (m i) (Y j) r.degree)
    (e (.inl j)) (e (.inr j)) (bound j)

theorem many_strict_powers (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (h : FiniteTest v g M) (X Y : J → Packet L) (nx : ∀ j, Nonempty (X j).D)
    (ny : ∀ j, Nonempty (Y j).D) (a b : J → ℕ)
    (fail : ∀ j, g (Y j) ^ b j < g (X j) ^ a j) :
    ∃ i, ∀ j, traceValue (M i) (∑ l, v l) (Y j) ^ b j <
      traceValue (M i) (∑ l, v l) (X j) ^ a j := by
  have nt (P : Packet L) (n : ℕ) (np : Nonempty P.D) : Nonempty (P.tensor n).D :=
    inferInstanceAs (Nonempty (Fin n → P.D))
  obtain ⟨i, e⟩ := many_strict r m h (fun j => (X j).tensor (a j))
    (fun j => (Y j).tensor (b j)) (fun j => nt _ _ (nx j)) (fun j => nt _ _ (ny j))
    (fun j => by rw [ordinary_power r, ordinary_power r]; exact fail j)
  refine ⟨i, fun j => ?_⟩
  simpa only [(trace_law r.degree (m i)).tensor] using e j

end ExteriorPowers

#print axioms ExteriorPowers.finite_margin
#print axioms ExteriorPowers.many_strict
#print axioms ExteriorPowers.many_strict_powers
