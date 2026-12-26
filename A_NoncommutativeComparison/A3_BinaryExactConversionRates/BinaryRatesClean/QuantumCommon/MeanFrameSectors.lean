import QuantumCommon.MeanFrameWeights

/-! Positive linear maps preserve the midpoint exactly if and only if
they transport both masses ray by ray. The ray (0,0) is interpreted as
the full pair, whereas a coordinate of zero mass in both rows is silent. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {T : Sq I →ₗ[ℂ] Sq J}
    {a b : I → ℝ} {c d : J → ℝ}

def frameSectors (T : Sq I →ₗ[ℂ] Sq J) (V : Sq I) (W : Sq J) (a b : I → ℝ) (c d : J → ℝ) : Prop :=
  ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
    T (pairField V (frameSlice a b r t)) = pairField W (frameSlice c d r t) ∧
    T (pairField V (frameSlice b a t r)) = pairField W (frameSlice d c t r)

theorem frame_transfer_weight (hp : ∀ X, X.PosSemidef → (T X).PosSemidef) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (h : T (pairField V a) = pairField W c)
    (hm : frameMatched (framePost T V W) a b c d) (g : ℝ → ℝ) :
    T (pairField V (fun i => a i * g (b i/a i))) = pairField W (fun j => c j * g (d j/c j)) :=
  (frameMix_iff T V hw _ _).mpr (frameMix_weight (framePost_psd hp V W) ha
    ((frameMix_iff T V hw _ _).mp h) hm g)

theorem frame_transfer_path (hp : ∀ X, X.PosSemidef → (T X).PosSemidef) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ j, 0 ≤ c j) (h : T (pairField V a) = pairField W c)
    (hm : frameMatched (framePost T V W) a b c d) (s : ℝ) :
    T (operatorPath V a b s) = operatorPath W c d s :=
  (frameMix_iff T V hw _ _).mpr (frameMix_edge (framePost_psd hp V W) ha hc
    ((frameMix_iff T V hw _ _).mp h) hm s)

theorem frame_mid_iff_matched (hp : ∀ X, X.PosSemidef → (T X).PosSemidef) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (h₁ : T (pairField V a) = pairField W c) (h₂ : T (pairField V b) = pairField W d) :
    T (operatorPath V a b (1/2)) = operatorPath W c d (1/2) ↔
      frameMatched (framePost T V W) a b c d := by
  constructor
  · intro h
    apply frame_mid_matched (framePost_psd hp V W) ha hb hc hd
      ((frameMix_iff T V hw _ _).mp h₁) ((frameMix_iff T V hw _ _).mp h₂)
    exact (frameMix_iff T V hw _ _).mp h
  · intro hm
    exact frame_transfer_path hp hw ha hc h₁ hm _

theorem frame_matched_iff_sectors (hp : ∀ X, X.PosSemidef → (T X).PosSemidef) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h₁ : T (pairField V a) = pairField W c) (h₂ : T (pairField V b) = pairField W d) :
    frameMatched (framePost T V W) a b c d ↔ frameSectors T V W a b c d := by
  constructor
  · intro hm r t _ _
    exact ⟨(frameMix_iff T V hw _ _).mpr (frameMix_slice (framePost_psd hp V W) ha
      ((frameMix_iff T V hw _ _).mp h₁) hm r t),
      (frameMix_iff T V hw _ _).mpr (frameMix_slice (framePost_psd hp V W) hb
      ((frameMix_iff T V hw _ _).mp h₂) (frameMatched_swap hm) t r)⟩
  · intro hs
    apply frameMix_slice_matched (framePost_psd hp V W) ha hb
    intro r t hr ht
    obtain ⟨h,g⟩ := hs r t hr ht
    exact ⟨(frameMix_iff T V hw _ _).mp h,(frameMix_iff T V hw _ _).mp g⟩

theorem frame_mid_iff_sectors (hp : ∀ X, X.PosSemidef → (T X).PosSemidef) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (h₁ : T (pairField V a) = pairField W c) (h₂ : T (pairField V b) = pairField W d) :
    T (operatorPath V a b (1/2)) = operatorPath W c d (1/2) ↔ frameSectors T V W a b c d :=
  (frame_mid_iff_matched hp hw ha hb hc hd h₁ h₂).trans
    (frame_matched_iff_sectors hp hw ha hb h₁ h₂)

theorem frame_sectors_iff (hp : ∀ X, X.PosSemidef → (T X).PosSemidef) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j) :
    frameSectors T V W a b c d ↔
      T (pairField V a) = pairField W c ∧ T (pairField V b) = pairField W d ∧
      ∀ s : ℝ, T (operatorPath V a b s) = operatorPath W c d s := by
  constructor
  · intro hs
    have h : T (pairField V a) = pairField W c ∧ T (pairField V b) = pairField W d := by
      have e {K : Type} (x y : K → ℝ) : frameSlice x y 0 0 = x := by
        funext i
        simp [frameSlice]
      simpa only [e] using hs 0 0 le_rfl le_rfl
    exact ⟨h.1,h.2,frame_transfer_path hp hw ha hc h.1
      ((frame_matched_iff_sectors hp hw ha hb h.1 h.2).mpr hs)⟩
  · rintro ⟨h₁,h₂,he⟩
    exact (frame_mid_iff_sectors hp hw ha hb hc hd h₁ h₂).mp (he _)

end QuantumCommon
