import QuantumCommon.AltPath

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- The largest weak eigenvalue in the support coordinates. -/
def altMaximum (u : WinFace X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty u.weakPos.1.eigenvalues

/-- The smallest strictly positive weak eigenvalue in the support coordinates. -/
def altMinimum (u : WinFace X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty u.weakPos.1.eigenvalues

def altScale (u : WinFace X) (v : WinFace Y) : ℝ :=
  max 1 (altMaximum u / altMinimum v)

section
omit [DecidableEq I] [DecidableEq G]

theorem le_altMaximum (u : WinFace X) (i : u.H) :
    u.weakPos.1.eigenvalues i ≤ altMaximum u :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem altMinimum_le (u : WinFace X) (i : u.H) :
    altMinimum u ≤ u.weakPos.1.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem altMinimum_pos (u : WinFace X) : 0 < altMinimum u :=
  (Finset.lt_inf'_iff _).mpr fun i _ => u.weakPos.eigenvalues_pos i

theorem altMaximum_pos (u : WinFace X) : 0 < altMaximum u := by
  obtain ⟨i⟩ := u.nh
  exact (u.weakPos.eigenvalues_pos i).trans_le (le_altMaximum u i)

theorem altCurve_lower (u : WinFace X) (s : ℝ) :
    (altCurve u 1 s - winSlope (altMaximum u)⁻¹ s • (1 : Sq u.W)).PosSemidef := by
  have h (i : u.H) : winSlope (altMaximum u)⁻¹ s ≤
      winSlope (1 * (u.weakPos.1.eigenvalues i)⁻¹) s := by
    rw [one_mul]
    have hi := one_div_le_one_div_of_le (u.weakPos.eigenvalues_pos i) (le_altMaximum u i)
    rcases hi.eq_or_lt with he | he
    · simp only [one_div] at he
      rw [he]
    simp only [one_div] at he
    exact (winSlope_strict (inv_pos.mpr (altMaximum_pos u)) he s).le
  have he := binEval_mono
    (binEffects_psd ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J)) h
  simpa only [altCurve, binEval, ← Finset.smul_sum, winGram u.weakPos u.hj] using he

theorem altCurve_upper (v : WinFace Y) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (winSlope (c * altMinimum v)⁻¹ s • (1 : Sq v.W) - altCurve v c⁻¹ s).PosSemidef := by
  have h (i : v.H) : winSlope (c⁻¹ * (v.weakPos.1.eigenvalues i)⁻¹) s ≤
      winSlope (c * altMinimum v)⁻¹ s := by
    rw [← mul_inv]
    have hi := one_div_le_one_div_of_le (mul_pos hc (altMinimum_pos v))
      (mul_le_mul_of_nonneg_left (altMinimum_le v i) hc.le)
    simp only [one_div] at hi
    rcases hi.eq_or_lt with he | he
    · rw [he]
    exact (winSlope_strict (inv_pos.mpr (mul_pos hc (v.weakPos.eigenvalues_pos i))) he s).le
  have he := binEval_mono
    (binEffects_psd ((v.weakPos.1.eigenvectorUnitary : Sq v.H)ᴴ * v.J)) h
  simpa only [altCurve, binEval, ← Finset.smul_sum, winGram v.weakPos v.hj] using he

/-- A lower bound on the entire matrix path for every channel. -/
theorem altScale_gap (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (altPath u v c s (choiOnPairs Ψ.toLinearMap) -
      (winSlope (altMaximum u)⁻¹ s - winSlope (c * altMinimum v)⁻¹ s) •
        (1 : Sq u.W)).PosSemidef := by
  have he := winRawMoments_dual Ψ (r := 1)
    (by rw [one_smul]; exact altCurve_upper v hc s :
      ((1 : ℝ) • (winSlope (c * altMinimum v)⁻¹ s • (1 : Sq v.W) -
        altCurve v c⁻¹ s)).PosSemidef)
  rw [one_smul] at he
  rw [altPath,winDual_eq,sub_smul]
  convert (altCurve_lower u s).add he using 1
  abel

end

/-- The spectral ratio works for every channel that realizes the anchor. -/
theorem altScale_each (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W) (ha : Ψ.apply u.core = v.core)
    {c : ℝ} (hc : altScale u v ≤ c) : WinMeets u v Ψ c := by
  obtain ⟨hc',he⟩ := max_le_iff.mp hc
  have hp := zero_lt_one.trans_le hc'
  have hi := one_div_le_one_div_of_le (altMaximum_pos u) ((div_le_iff₀ (altMinimum_pos v)).mp he)
  simp only [one_div] at hi
  refine ⟨ha,hc',fun s _ _ hs => ?_⟩
  have hl : winSlope (c * altMinimum v)⁻¹ s ≤ winSlope (altMaximum u)⁻¹ s := by
    rcases hi.eq_or_lt with h | h
    · rw [h]
    exact (winSlope_strict (inv_pos.mpr (mul_pos hp (altMinimum_pos v))) h s).le
  rw [← altPath_eq hx hy u v hp hs]
  simpa only [sub_add_cancel] using
    (altScale_gap u v Ψ hp s).add (PosSemidef.one.smul (sub_nonneg.mpr hl))

theorem altScale_some (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) : ∃ c : ℝ, 1 ≤ c ∧ ∃ Ψ, WinMeets u v Ψ c := by
  obtain ⟨C,hC⟩ := altDomain_nonempty hx hy u v
  obtain ⟨Ψ,_,ha,_⟩ := winSDP_iff.mp hC
  exact ⟨altScale u v,le_max_left _ _,Ψ,altScale_each (hx 0).1 (hy 0).1 u v Ψ ha le_rfl⟩

end QuantumCommon
