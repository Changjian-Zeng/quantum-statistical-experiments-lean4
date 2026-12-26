import QuantumCommon.WinMomentScalar

/-! Transfer of signed power comparisons and closure at z = 1. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {U V I : Type} [Fintype U] [Fintype V]
    {P : U → Sq I} {Q : V → Sq I} {x : U → ℝ} {y : V → ℝ}
    {a : U → ℕ} {b : V → ℕ} {c d s : ℝ}

theorem winEval_mul (P : U → Sq I) (d : ℝ) (f : U → ℝ) :
    binEval P (fun i => d * f i) = d • binEval P f := by
  simp only [binEval, mul_smul, smul_sum]

theorem winEval_power (P : U → Sq I) (z : ℝ) (a : U → ℕ) :
    binEval P (fun i => z^(a i)) =
      (∑ i, P i) + (z-1) • binEval P (fun i => binSum z (a i)) := by
  simp_rw [binSum_power]
  rw [binEval_affine, one_smul]

theorem winMoment_map (hp : ∀ i, (P i).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hc : 0 < c)
    (hm : WinMoment P Q x y c) (hd : 0 < d)
    (ha : ∀ i, d * (x i)⁻¹ ≤ 2^a i) (hb : ∀ j, (2:ℝ)^(b j+1) ≤ d*(c⁻¹*(y j)⁻¹))
    (hl : -1 ≤ s) (hu : s ≤ 1) (hs : s ≠ 0) :
    (s⁻¹ • (binEval P (fun i => ((2:ℝ)^s)^(a i)) -
      binEval Q (fun j => ((2:ℝ)^s)^(b j+1)))).PosSemidef := by
  have h₁ := binEval_mono hp (fun i => winMoment_lower hd (hx i) (ha i) s)
  have h₂ := binEval_mono hq (fun j => winMoment_upper hd hc (hy j) (hb j) s)
  simp only [winEval_mul] at h₁ h₂
  have h₃ := (hm s hl hu hs).smul (Real.rpow_pos_of_pos hd s).le
  rw [smul_comm] at h₃
  simp only [smul_sub] at h₃ ⊢
  simpa only [sub_add_sub_cancel] using (h₁.add h₃).add h₂

theorem winMoment_nonzero (hp : ∀ i, (P i).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (ht : ∑ i, P i = ∑ j, Q j) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hc : 0 < c)
    (hm : WinMoment P Q x y c) (hd : 0 < d)
    (ha : ∀ i, d * (x i)⁻¹ ≤ 2^a i) (hb : ∀ j, (2:ℝ)^(b j+1) ≤ d*(c⁻¹*(y j)⁻¹))
    {z : ℝ} (hl : 1/2 ≤ z) (hu : z ≤ 2) (hz : z ≠ 1) :
    (binEval P (fun i => binSum z (a i)) -
      binEval Q (fun j => binSum z (b j+1))).PosSemidef := by
  obtain ⟨s,hl',hu',rfl⟩ := winMoment_exp hl hu
  have hs : s ≠ 0 := fun e => hz (by rw [e, Real.rpow_zero])
  have h := winMoment_map hp hq hx hy hc hm hd ha hb hl' hu' hs
  rw [winEval_power, winEval_power, ht, add_sub_add_left_eq_sub, ← smul_sub, smul_smul] at h
  have h' := winMoment_sign hs
  have hr := h.smul (inv_pos.mpr h').le
  rwa [smul_smul, inv_mul_cancel₀ h'.ne', one_smul] at hr

theorem winEval_continuous (P : U → Sq I) (a : U → ℕ) :
    Continuous (fun z => binEval P (fun i => binSum z (a i))) := by
  unfold binEval binSum
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun z : ℝ => ∑ j ∈ range (a i), z^j) :=
    continuous_finsetSum _ fun j _ => continuous_id.pow j
  exact h.smul (continuous_const (y := P i))

open scoped MatrixOrder in
theorem winInterval_close [Fintype I] [DecidableEq I]
    (h : ∀ z : ℝ, 1/2 ≤ z → z ≤ 2 → z ≠ 1 →
      (binEval P (fun i => binSum z (a i)) -
        binEval Q (fun j => binSum z (b j + 1))).PosSemidef) : BinInterval P Q a b := by
  intro z hl hu
  by_cases hz : z = 1
  · subst z
    let A := {w : ℝ | (binEval P (fun i => binSum w (a i)) -
        binEval Q (fun j => binSum w (b j + 1))).PosSemidef}
    have hc : IsClosed A := by
      unfold A
      simp_rw [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_le continuous_const
        ((winEval_continuous P a).sub (winEval_continuous Q (fun j => b j+1)))
    have hi : Set.Ioc (1:ℝ) 2 ⊆ A := fun w hw => h w (by linarith [hw.1]) hw.2 hw.1.ne'
    have ht := hc.closure_subset_iff.mpr hi
    rw [closure_Ioc (by norm_num : (1:ℝ) ≠ 2)] at ht
    exact ht (show (1:ℝ) ∈ Set.Icc (1:ℝ) 2 from ⟨le_rfl, by norm_num⟩)
  exact h z hl hu hz

end QuantumCommon
