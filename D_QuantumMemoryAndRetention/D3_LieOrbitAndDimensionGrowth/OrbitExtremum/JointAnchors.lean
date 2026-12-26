import AnchorLimit

noncomputable section
namespace JointAnchors
open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 900000
open JointOrdered JointTransport JointPowers JointInterior
open scoped Matrix.Norms.L2Operator

variable {κ ι : Type} [Fintype κ] [Fintype ι]
    {x : κ → ℝ} {s : Set ℝ} {w : ℝ → ℝ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]

omit [Fintype ι] in
theorem positive_tests (index : κ → ι) {n : ℕ} (h : Separated x s n)
    {δ : ℝ} (hd : 0 < δ) {P : (ι → ℝ) → Prop}
    (he : ∀ b ∈ box ι δ, Allowed x n (b ∘ index) → P b) :
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ box ι r, P b := by
  obtain ⟨ρ, hp, valid⟩ := amplitude_box x h
  refine ⟨min δ ρ, lt_min hd hp, ?_⟩
  intro b hb
  exact he b (box_mono (min_le_left _ _) hb)
    (valid _ (fun i => box_mono (min_le_right δ ρ) hb (index i)))

omit [Fintype ι] in
theorem derivative_limit [DecidableEq ι] (hx : Function.Injective x)
    (hs : IsClosed s) (avoid : ∀ i, x i ∉ s)
    (hw : Continuous w) (g : κ → ℝ → E) (hg : ∀ i, ContinuousAt (g i) (x i))
    (hi : ∀ i, ∀ᶠ n in atTop,
      Integrable (fun t => (w t * pulse n (x i) t) • g i t) volume)
    (f : ℕ → (ι → ℝ) → E) (index : κ → ι)
    (var : ∀ n, Separated x s n → ∀ i,
      fderiv ℝ (f n) 0 (Pi.single (index i) 1) =
        ∫ t, (w t * pulse n (x i) t) • g i t) (i : κ) :
    Tendsto (fun n => fderiv ℝ (f n) 0 (Pi.single (index i) 1))
      atTop (𝓝 (w (x i) • g i (x i))) := by
  refine (variation_limit hw.continuousAt (hg i) (hi i)).congr' ?_
  filter_upwards [eventually_separated hx hs avoid] with n hn
  exact (variation_formula n (x i) w (g i)).trans (var n hn i).symm

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]
    (W : Submodule ℝ (Pair I J)) (C : Pair I J) (q p : ℕ)

theorem pulse_blocks (hq : 0 < q) (hp : 0 < p)
    (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hW : JointSelf W)
    (hb : ClosedBrackets W) (central : ∀ u : W, Commute C (u : Pair I J))
    (hx : Function.Injective x) (hs : IsClosed s) (avoid : ∀ i, x i ∉ s)
    (hw : Continuous w) (pos : ∀ i, 0 < w (x i)) (g : κ → ℝ → W)
    (hg : ∀ i, ContinuousAt (g i) (x i))
    (hi : ∀ i, ∀ᶠ n in atTop,
      Integrable (fun t => (w t * pulse n (x i) t) • g i t) volume)
    (ind : LinearIndependent ℝ (fun i => g i (x i)))
    (dim : Fintype.card κ = Module.finrank ℝ W)
    (f : ℕ → (ι → ℝ) → W) (index : κ → ι)
    (var : ∀ n, Separated x s n → ∀ i,
      fderiv ℝ (f n) 0 (Pi.single (index i) 1) =
        ∫ t, (w t * pulse n (x i) t) • g i t)
    (smooth : ∀ᶠ n in atTop, ContDiffAt ℝ 1 (f n) 0)
    (logs : ∃ᶠ n in atTop, Separated x s n → ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ box ι δ, Allowed x n (b ∘ index) → LogRatio W C q p (f n b))
    (H : W) (D : τ → W) (X : τ → Sq I) (Y : τ → Sq J)
    (ex : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (ey : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) :
    ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
      Channel F ∧ Channel R ∧ ∀ i, F (copies (X i) q) = copies (Y i) p ∧
        R (copies (Y i) p) = copies (X i) q := by
  have lim := derivative_limit hx hs avoid hw g hg hi f index var
  refine anchor_blocks W C q p hq hp hc hW hb central f index
    (fun i => g i (x i)) (fun i => w (x i)) pos ind dim lim smooth ?_ H D X Y ex ey
  refine (logs.and_eventually (eventually_separated hx hs avoid)).mono ?_
  rintro n ⟨hl, hn⟩
  obtain ⟨δ, hd, test⟩ := hl hn
  exact positive_tests index hn hd test

end JointAnchors