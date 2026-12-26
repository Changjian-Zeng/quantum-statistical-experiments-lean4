import QuantumCommon.SpinRemainder
import QuantumCommon.SpinInput

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {n m k : ℕ}

def spinTrial (L : SpinPieces n m (spinCap n m)) {a : ℕ} (t : Fin a → ℝ)
    (r c : ℝ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ waveExperiment
    (fun i : Fin b × SpinIndex n m (spinCap n m) => spinSpread L i.2) t r c

theorem spin_trial_count (L : SpinPieces n m (spinCap n m)) {a : ℕ} (t : Fin a → ℝ)
    {z H s w c : ℝ} (hc : 0 < c) (hg : bandGrid z H s w t)
    (hr : ∀ b t j, (L b t j).rank ≤ k)
    (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (he : spinTrial L t (s*w) c) : (a:ℝ)*c^2 ≤ (k:ℝ) := by
  obtain ⟨b,hb,hh⟩ := he
  let _ : NeZero b := ⟨hb.ne'⟩
  let K := fun i : Fin b × SpinIndex n m (spinCap n m) => spinSpread L i.2
  have ht : ∀ i : Fin b, ∑ j, (K (i,j))ᴴ * K (i,j) = 1 := fun _ => spin_spread_full L hf
  simpa only [Fintype.card_fin] using
    wave_window K ht (fun i => spin_spread_rank L hr i.2) t hc hg.2
      (wave_resolved K t (wave_experiment K t hh))

theorem spin_grid (n m k : ℕ) {d w H D s M c : ℝ} (z : ℝ)
    (hn : 0 < (n:ℝ)) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w)))
    (hM : 0 < M) (hc : 0 < c) (hp : 1 ≤ k) :
    ∃ a : ℕ, ∃ t : Fin a → ℝ, bandGrid z H s w t ∧
    ∀ L : SpinPieces n m (spinCap n m), (∀ b t j, (L b t j).rank ≤ k) →
      (∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1) →
      (M < n/w^3 → spinTrial L t (s*w) c) →
      bandConstant D s c M * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨a,t,hg,h⟩ := band_capacity_grid z hn hd hw hD hs hwd hH hM hc hp
  exact ⟨a,t,hg,fun L hr hf ht => h fun h₀ => spin_trial_count L t hc hg hr hf (ht h₀)⟩

end QuantumCommon
