import QuantumSynergy.ActiveTest
import QuantumSynergy.SharedTransfer

namespace QuantumSynergy
open CatalystCenterPetz

variable {h d : ℕ}

/-- All valid distinct source rows on a single support, and all valid targets. -/
def CommonEquality (K : Experiment h d) : Prop :=
  ∀ {m n : ℕ}, 0 < n → ∀ X : Experiment h m, IsValidExperiment X →
    (∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) →
    Function.Injective X → ∀ Y : Experiment h n, IsValidExperiment Y →
      catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y

theorem common_iff_faithful (hh : 0 < h) (K : Experiment h d) :
    CommonEquality K ↔ UniversalEquality K := by
  constructor
  · intro all m n hn X hx inj Y hy
    exact all hn X hx.isValid (faithful_ranges hx) inj Y hy
  · intro all m n hn X hx he inj Y hy
    obtain ⟨r, Z, hz, xz, zx⟩ := compress_shared hh hx he
    apply transfer_rate Y K xz zx
    exact all hn Z hz (fun {i j} e => inj ((source_equality_iff xz zx i j).mpr e)) Y hy

theorem binary_walk (K : Experiment 2 d) (hk : IsPairwiseNonOrthogonal K) :
    MultiHypCatalysis.HasSpanningWord K := by
  have tr : Matrix.trace (K 0 * K 1) ≠ 0 := by
    intro hz
    have pos := hk.2.2 0 1
    rw [hz, Complex.zero_re] at pos
    exact lt_irrefl _ pos
  have w := MultiHypCatalysis.h2_universal_spanning_word (d := fun _ : Fin 1 => d)
    (fun _ => K) (fun _ => tr)
  exact ⟨_, w.1, w.2.1 0⟩

end QuantumSynergy
