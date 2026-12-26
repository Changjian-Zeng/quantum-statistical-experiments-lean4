import QuantumCommon.AtReturnCompare

noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1800000

variable {D : ℕ → Type} [∀ n, Fintype (D n)]

/-- Each minimum gives a lower bound on all normalized scores. The common
    infimum therefore works even without an independent sign hypothesis. -/
theorem atReturn_interlace (hne : ∀ n, 0 < n → Nonempty (D n))
    (S : (n : ℕ) → D n → ℝ)
    (h : ∀ n m : ℕ, 0 < n → 0 < m → ∀ g, ∃ j,
      S m j ≤ (m:ℝ)/n*S n g + 2*log (Fintype.card (D m))) :
    ∃ x : ℝ, ∀ n : ℕ, 0 < n → (∀ g, n*x ≤ S n g) ∧
      ∃ g, S n g ≤ n*x + 2*log (Fintype.card (D n)) := by
  let T := {x : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ g, x = S n g / n}
  obtain ⟨i⟩ := hne 1 one_pos
  have hT : T.Nonempty := ⟨S 1 i / 1,1,one_pos,i,by simp⟩
  have hl (m : ℕ) (hm : 0 < m) : ∃ j,
      (S m j - 2*log (Fintype.card (D m))) / m ∈ lowerBounds T := by
    have : Nonempty (D m) := hne m hm
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (S m) Finset.univ_nonempty
    refine ⟨j,?_⟩
    rintro x ⟨n,hn,g,rfl⟩
    obtain ⟨k,hk⟩ := h n m hn hm g
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm),sub_le_iff_le_add]
    refine (hj _ (Finset.mem_univ k)).trans (hk.trans_eq ?_)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (m:ℝ)]
  obtain ⟨j,hj⟩ := hl 1 one_pos
  have hlow : BddBelow T := ⟨_,hj⟩
  refine ⟨sInf T,fun n hn => ⟨fun g => ?_,?_⟩⟩
  · rw [mul_comm,← le_div_iff₀ (Nat.cast_pos.mpr hn)]
    exact csInf_le hlow ⟨n,hn,g,rfl⟩
  · obtain ⟨g,hg⟩ := hl n hn
    have hh := le_csInf hT hg
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn),sub_le_iff_le_add,mul_comm] at hh
    exact ⟨g,hh⟩

/-- One function on the entire closed square, for a single fixed table family. -/
theorem atReturn_band (hne : ∀ n, 0 < n → Nonempty (D n))
    (a : (n : ℕ) → Fin 2 → D n → ℝ) (c : (n : ℕ) → D n → ℝ)
    (h : ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
      ∀ n m : ℕ, 0 < n → 0 < m → ∀ g, ∃ j,
      atScore (a m 0 j) (a m 1 j) (c m j) u v ≤
        (m:ℝ)/n*atScore (a n 0 g) (a n 1 g) (c n g) u v +
          2*log (Fintype.card (D m))) :
    ∃ X : ℝ → ℝ → ℝ, ∀ n : ℕ, 0 < n → AtBand n X (a n) (c n) := by
  have hX (u v : ℝ) : ∃ x : ℝ, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
      ∀ n : ℕ, 0 < n → (∀ g, n*x ≤ atScore (a n 0 g) (a n 1 g) (c n g) u v) ∧
      ∃ g, atScore (a n 0 g) (a n 1 g) (c n g) u v ≤ n*x + 2*log (Fintype.card (D n)) := by
    by_cases hu : u ∈ Set.Icc (0:ℝ) 1
    · by_cases hv : v ∈ Set.Icc (0:ℝ) 1
      · obtain ⟨x,hx⟩ := atReturn_interlace hne
          (fun n g => atScore (a n 0 g) (a n 1 g) (c n g) u v) (h u v hu hv)
        exact ⟨x,fun _ _ => hx⟩
      · exact ⟨0,fun _ hv' => (hv hv').elim⟩
    · exact ⟨0,fun hu' => (hu hu').elim⟩
  choose X hX using hX
  exact ⟨X,fun n hn u v hu hv => hX u v hu hv n hn⟩

end QuantumCommon
