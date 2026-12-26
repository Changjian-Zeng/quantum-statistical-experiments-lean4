import QuantumCommon.UniversalTest
import QuantumCommon.CalibTritRank
import QuantumCommon.SpanPad

namespace QuantumCommon

/-- Three input dimensions and rank-two source states suffice at every
nontrivial even threshold. All target rows have exactly the stated rank. -/
theorem trit_critical (n : ℕ) (hn : 0 < n) :
    ∃ (X : SharpLabels n → Matrix (Fin 3) (Fin 3) ℂ)
      (Y : SharpLabels n → Matrix (SharpOutput n) (SharpOutput n) ℂ),
      CriticalFamily X Y ∧ (∀ i, (X i).rank = 2) ∧ ∀ i, (Y i).rank = n+1 := by
  obtain ⟨X,Y,hx,hy,hcrit⟩ := realize_critical (tritSource n) (tritTarget n)
    tritSource_nonzero tritTarget_nonzero tritSource_le
    ⟨_,_,tritSource_bad hn,tritTarget_bad hn⟩ (fun h hs => trit_small_cross hn h hs)
  exact ⟨X,Y,hcrit,fun i => by rw [Matrix.rank,hx]; exact tritSource_finrank i,
    fun i => by rw [Matrix.rank,hy]; exact trit_rank_eq i⟩

theorem padded_trit {a b n : ℕ} (ha : 3 ≤ a) (hb : n+2 ≤ b) (hn : 0 < n) :
    ∃ (X : SharpLabels n → Matrix (Fin a) (Fin a) ℂ)
      (Y : SharpLabels n → Matrix (Fin b) (Fin b) ℂ),
      CriticalFamily X Y ∧ (∀ i, (X i).rank = 2) ∧ ∀ i, (Y i).rank = n+1 := by
  obtain ⟨P,Q,hc,hp,hq⟩ := trit_critical n hn
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ Fin a) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  obtain ⟨f⟩ : Nonempty (SharpOutput n ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [sharp_output_card,Fintype.card_fin] using hb)
  obtain ⟨P',Q',hc',he,hf⟩ := critical_pad hc e f
  exact ⟨P',Q',hc',fun i => (he i).trans (hp i),fun i => (hf i).trans (hq i)⟩

theorem universal_rate_test_iff {a b r k : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (hr : 0 < r) :
    UniversalRateTest a b r k ↔ rateTestSize a b r ≤ k := by
  refine ⟨fun hu => ?_,rate_test_upper⟩
  have hlo := pair_lower ha hb hr hu
  unfold rateTestSize
  split
  · exact hlo
  · by_cases hs : min (b-1) r ≤ 1
    · omega
    let n := min (b-1) r - 1
    obtain ⟨P,Q,hc,_,hq⟩ := padded_trit (a := a) (b := b) (n := n)
      (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
    have hr' : ∀ i, (Q i).rank ≤ r := fun i => by rw [hq]; dsimp [n]; omega
    have hh := critical_lower hc hr' hu
    rw [sharp_labels_card] at hh
    dsimp [n] at hh
    omega

theorem least_rate_test {a b r : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (hr : 0 < r) :
    IsLeast {k | UniversalRateTest a b r k} (rateTestSize a b r) :=
  ⟨rate_test_upper le_rfl,fun _ hk => (universal_rate_test_iff ha hb hr).mp hk⟩

end QuantumCommon
