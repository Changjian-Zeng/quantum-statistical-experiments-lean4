import QuantumCommon.AltWidth

/-! A bound for every denominator of the equally spaced interior grid. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {W : ℝ} {N : ℕ}

theorem altQuadSpeed_size (hw : 0 < W) (hN : 2 ≤ N)
    (hn : 8 * exp 1 * W ≤ (N:ℝ)) :
    WinSize W (exp (16 * exp 1 * W^2 / N)) N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 16 * exp 1 * W^2 / (N:ℝ) ≤ 2*W := by
    rw [div_le_iff₀ hp]
    calc
      _ = 2*W * (8 * exp 1 * W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have hb : 4*W ≤ (N:ℝ) := by
    have ht := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).le
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right ht hw.le] :
      4*W ≤ 8 * exp 1 * W) hn
  unfold WinSize
  rw [log_exp]
  refine ⟨hw.le,hN,by linarith,?_⟩
  calc
    _ ≤ (4*W)^2 * exp 1 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (exp_pos _).le
    _ = _ := by rw [mul_div_cancel₀ _ hp.ne']; ring

omit [DecidableEq I] [DecidableEq G] in
theorem altQuadSpeed_span (u : WinFace X) (v : WinFace Y) {c : ℝ} (hc : 0 < c)
    (h₁ : WinFits u v 1 W) (h₂ : WinFits u v c W) : log c ≤ 2 * W := by
  obtain ⟨j⟩ := v.nh
  have h := h₁.2 j
  have k := h₂.2 j
  rw [inv_one,one_mul] at h
  rw [log_mul (inv_pos.mpr hc).ne' (inv_pos.mpr (v.weakPos.eigenvalues_pos j)).ne',
    log_inv] at k
  linarith only [(abs_le.mp h).2,(abs_le.mp k).1]

theorem altQuadSpeed_large (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hw : 0 < W)
    (hf : ∀ c, 1 ≤ c → c ≤ altOpt u v → WinFits u v c W)
    (hN : 2 ≤ N) (hn : 8 * exp 1 * W ≤ (N:ℝ)) :
    log (altOpt u v) - log (altCut u v (winNetNat N)) ≤ 32 * exp 1 * W^2 / N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let r := exp (16 * exp 1 * W^2 / N)
  have hr : 1 < r := one_lt_exp_iff.mpr (by positivity)
  have hr' := zero_lt_one.trans hr
  have ho : 0 < altOpt u v := zero_lt_one.trans_le (altOpt_spec hx hy u v).1
  have hc : 0 < altCut u v (winNetNat N) :=
    zero_lt_one.trans_le (altCut_lower hx hy u v (winNetNat_good hN)).1
  have h : altOpt u v ≤ altCut u v (winNetNat N) * r * r := by
    apply altCut_recover hx hy u v hr hN
    intro c h₁ h₂ C hC
    obtain ⟨Ψ,_,he,hq⟩ := winSDP_iff.mp hC
    exact ⟨Ψ,winPoly_meets (hx 0).1 (hy 0).1 u v h₁ hr (hf c h₁ h₂)
      (altQuadSpeed_size hw hN hn) Ψ he hq⟩
  have hl := log_le_log ho h
  rw [log_mul (mul_pos hc hr').ne' hr'.ne', log_mul hc.ne' hr'.ne'] at hl
  have he : log r = 16 * exp 1 * W^2 / N := log_exp _
  rw [he] at hl
  rw [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

theorem altQuadSpeed_width (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hw : 0 ≤ W)
    (hf : ∀ c, 1 ≤ c → c ≤ altOpt u v → WinFits u v c W) (hN : 2 ≤ N) :
    log (altOpt u v) - log (altCut u v (winNetNat N)) ≤ 32 * exp 1 * W^2 / N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ho := (altOpt_spec hx hy u v).1
  have hc := (altCut_lower hx hy u v (winNetNat_good hN)).1
  have hb : log (altOpt u v) - log (altCut u v (winNetNat N)) ≤ 2*W :=
    (sub_le_self _ (log_nonneg hc)).trans (altQuadSpeed_span u v (zero_lt_one.trans_le ho)
      (hf _ le_rfl ho) (hf _ ho le_rfl))
  rcases hw.eq_or_lt with he | he
  · subst W
    simpa using hb
  rcases le_total (8 * exp 1 * W) (N:ℝ) with hl | hl
  · exact altQuadSpeed_large hx hy u v he hf hN hl
  apply hb.trans
  rw [le_div_iff₀ hp]
  calc
    _ ≤ 2*W * (8 * exp 1 * W) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 16 * exp 1 * W^2 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem altQuadSpeed (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      log (altOpt u v) - log (altCut u v (winNetNat N)) ≤ D / (N:ℝ) := by
  obtain ⟨L,hL,hf⟩ := winFits_some u v 1
  obtain ⟨ho,hs,_⟩ := altOpt_spec hx hy u v
  let W := L + log (altScale u v)
  have hw : 0 ≤ W := add_nonneg hL (log_nonneg (ho.trans hs))
  have hfit (c : ℝ) (hc : 1 ≤ c) (he : c ≤ altOpt u v) : WinFits u v c W :=
    altFits_range hf hc (he.trans hs)
  refine ⟨32 * exp 1 * W^2 + 1,by positivity,fun N hN => ?_⟩
  exact (altQuadSpeed_width hx hy u v hw hfit hN).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

end QuantumCommon
