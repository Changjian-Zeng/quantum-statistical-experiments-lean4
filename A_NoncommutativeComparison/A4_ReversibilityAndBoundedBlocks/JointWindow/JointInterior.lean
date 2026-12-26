import ColumnRank
import JointPowers

noncomputable section
namespace JointInterior

open Matrix NormedSpace JointOrdered JointTransport JointPowers Filter Set
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1200000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ι κ τ : Type} [Fintype ι] (W : Submodule ℝ (Pair I J)) (C : Pair I J) (q p : ℕ)

def LogRatio (x : W) : Prop :=
  Real.log (exp C.1 * exp x.val.1).trace.re =
    (p : ℝ) / q * Real.log (exp C.2 * exp x.val.2).trace.re

theorem log_patch (f : (ι → ℝ) → W) (smooth : ContDiffAt ℝ 1 f 0)
    (full : Function.Surjective (fderiv ℝ f 0)) {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ t ∈ box ι δ, LogRatio W C q p (f t)) :
    ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ U ⊆ f '' box ι δ ∧
      ∀ x ∈ U, LogRatio W C q p x :=
  positive_patch smooth full hd hl

variable [Nonempty I] [Nonempty J]

theorem interior_blocks (hq : 0 < q) (hp : 0 < p)
    (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W) (hb : ClosedBrackets W)
    (central : ∀ x : W, Commute C (x : Pair I J))
    (f : (ι → ℝ) → W) (smooth : ContDiffAt ℝ 1 f 0)
    (full : Function.Surjective (fderiv ℝ f 0)) {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ t ∈ box ι δ, LogRatio W C q p (f t))
    (H : W) (D : τ → W) (X : τ → Sq I) (Y : τ → Sq J)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) :
    ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
      Channel F ∧ Channel R ∧ ∀ i, F (copies (X i) q) = copies (Y i) p ∧
        R (copies (Y i) p) = copies (X i) q := by
  obtain ⟨U, hu, ne, _, he⟩ := log_patch W C q p f smooth full hd hl
  exact (rational_blocks W C q p hq hp hc hs hb central hu ne he H D X Y hx hy).2

variable [Fintype κ] [DecidableEq ι]

omit [Nonempty I] [Nonempty J] in
theorem finite_level (f : ℕ → (ι → ℝ) → W) (index : κ → ι)
    (a : κ → W) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hi : LinearIndependent ℝ a)
    (hc : Fintype.card κ = Module.finrank ℝ W)
    (lim : ∀ i, Tendsto (fun n => fderiv ℝ (f n) 0 (Pi.single (index i) 1))
        atTop (𝓝 (w i • a i)))
    (smooth : ∀ᶠ n in atTop, ContDiffAt ℝ 1 (f n) 0)
    (log_data : ∃ᶠ n in atTop, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ box ι δ, LogRatio W C q p (f n t)) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧ Function.Surjective (fderiv ℝ (f n) 0) ∧
      ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ U ⊆ f n '' box ι δ ∧
        ∀ x ∈ U, LogRatio W C q p x := by
  have rank := eventual_submersion f index a w hw hi hc lim
  obtain ⟨n, ⟨δ, hd, hl⟩, hn, hg⟩ := (log_data.and_eventually (rank.and smooth)).exists
  exact ⟨n, δ, hd, hn, log_patch W C q p (f n) hg hn hd hl⟩

theorem anchor_blocks (hq : 0 < q) (hp : 0 < p)
    (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W) (hb : ClosedBrackets W)
    (central : ∀ x : W, Commute C (x : Pair I J))
    (f : ℕ → (ι → ℝ) → W) (index : κ → ι)
    (a : κ → W) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hi : LinearIndependent ℝ a)
    (dim : Fintype.card κ = Module.finrank ℝ W)
    (lim : ∀ i, Tendsto (fun n => fderiv ℝ (f n) 0 (Pi.single (index i) 1))
        atTop (𝓝 (w i • a i)))
    (smooth : ∀ᶠ n in atTop, ContDiffAt ℝ 1 (f n) 0)
    (log_data : ∃ᶠ n in atTop, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ box ι δ, LogRatio W C q p (f n t))
    (H : W) (D : τ → W) (X : τ → Sq I) (Y : τ → Sq J)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) :
    ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
      Channel F ∧ Channel R ∧ ∀ i, F (copies (X i) q) = copies (Y i) p ∧
        R (copies (Y i) p) = copies (X i) q := by
  obtain ⟨_, _, _, _, U, hu, ne, _, he⟩ :=
    finite_level W C q p f index a w hw hi dim lim smooth log_data
  exact (rational_blocks W C q p hq hp hc hs hb central hu ne he H D X Y hx hy).2

end JointInterior