import QuantumSpectral.PathSpace

/-! A finite number of local estimates controls the endpoints of a path.
Neither the test function nor the bound is used in choosing that number. -/
namespace QuantumSpectral
open Filter
open scoped Topology

theorem path_oscillation {m : ℕ} {x y : Space m} (γ : Path x y)
    {W : Set (Space m)} (hw : W ∈ 𝓝 (0 : Space m)) (a : ℝ) :
    ∃ N : ℕ, ∀ (F : unitInterval → ℂ) (b : ℝ), 0 ≤ b →
      (∀ s t, (a : ℂ) • (γ t - γ s) ∈ W → ‖F t - F s‖ ≤ b) →
      ‖F 1 - F 0‖ ≤ N * b := by
  let R : Set unitInterval := {t | ∃ N : ℕ, ∀ (F : unitInterval → ℂ) (b : ℝ), 0 ≤ b →
    (∀ s u, (a : ℂ) • (γ u - γ s) ∈ W → ‖F u - F s‖ ≤ b) →
    ‖F t - F 0‖ ≤ N * b}
  have start : (0 : unitInterval) ∈ R := ⟨0, fun _ _ _ _ => by simp⟩
  have extend (s t : unitInterval) (hs : s ∈ R)
      (e : (a : ℂ) • (γ t - γ s) ∈ W) : t ∈ R := by
    obtain ⟨N, hN⟩ := hs
    refine ⟨N+1, fun F b hb h => ?_⟩
    calc
      ‖F t - F 0‖ ≤ ‖F t - F s‖ + ‖F s - F 0‖ := by
        simpa only [dist_eq_norm] using dist_triangle (F t) (F s) (F 0)
      _ ≤ b + N * b := add_le_add (h s t e) (hN F b hb h)
      _ = ((N+1 : ℕ) : ℝ) * b := by push_cast; ring
  have forward : IsOpen R := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    have c : Continuous (fun t => (a : ℂ) • (γ t - γ s)) :=
      (show Continuous (fun _ : unitInterval => (a : ℂ)) from continuous_const).smul
        (γ.continuous.sub (show Continuous (fun _ : unitInterval => γ s) from continuous_const))
    have near : ∀ᶠ t in 𝓝 s, (a : ℂ) • (γ t - γ s) ∈ W :=
      c.continuousAt.preimage_mem_nhds (by simpa using hw)
    exact near.mono fun t h => extend s t hs h
  have reverse : IsOpen Rᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    have c : Continuous (fun t => (a : ℂ) • (γ s - γ t)) :=
      (show Continuous (fun _ : unitInterval => (a : ℂ)) from continuous_const).smul
        ((show Continuous (fun _ : unitInterval => γ s) from continuous_const).sub γ.continuous)
    have near : ∀ᶠ t in 𝓝 s, (a : ℂ) • (γ s - γ t) ∈ W :=
      c.continuousAt.preimage_mem_nhds (by simpa using hw)
    exact near.mono fun t h ht => hs (extend t s ht h)
  have both : IsClopen R := ⟨isOpen_compl_iff.mp reverse, forward⟩
  have all : R = Set.univ := both.eq_univ ⟨0, start⟩
  have finish : (1 : unitInterval) ∈ R := all.symm ▸ Set.mem_univ _
  exact finish

end QuantumSpectral
