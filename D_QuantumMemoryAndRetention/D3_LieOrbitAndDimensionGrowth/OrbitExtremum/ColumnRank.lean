import PositiveInterior
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace JointInterior

open Filter Set
open scoped Topology

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype ι] in
theorem surjective_of_columns (L : (ι → ℝ) →L[ℝ] E) (v : κ → ι → ℝ)
    (hi : LinearIndependent ℝ (fun i => L (v i)))
    (hc : Fintype.card κ = Module.finrank ℝ E) : Function.Surjective L := by
  have h : Submodule.span ℝ (Set.range (fun i => L (v i))) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  rw [hi.span_eq_top_of_card_eq_finrank' hc] at h
  exact LinearMap.range_eq_top.mp (top_unique h)

omit [Fintype ι] in
theorem eventually_full (L : ℕ → (ι → ℝ) →L[ℝ] E) (v : κ → ι → ℝ)
    (a : κ → E) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hi : LinearIndependent ℝ a)
    (hc : Fintype.card κ = Module.finrank ℝ E)
    (lim : ∀ i, Tendsto (fun n => L n (v i)) atTop (𝓝 (w i • a i))) :
    ∀ᶠ n in atTop, Function.Surjective (L n) := by
  let b (i : κ) := w i • a i
  have hb : LinearIndependent ℝ b :=
    hi.units_smul (fun i => Units.mk0 (w i) (hw i).ne')
  have ht : Tendsto (fun n i => L n (v i)) atTop (𝓝 b) := tendsto_pi_nhds.mpr lim
  exact (ht.eventually hb.eventually).mono fun n hn => surjective_of_columns (L n) v hn hc

variable [DecidableEq ι]

omit [Fintype ι] in
theorem eventual_submersion (f : ℕ → (ι → ℝ) → E) (index : κ → ι)
    (a : κ → E) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hi : LinearIndependent ℝ a)
    (hc : Fintype.card κ = Module.finrank ℝ E)
    (lim : ∀ i, Tendsto (fun n => fderiv ℝ (f n) 0 (Pi.single (index i) 1))
        atTop (𝓝 (w i • a i))) :
    ∀ᶠ n in atTop, Function.Surjective (fderiv ℝ (f n) 0) :=
  eventually_full (fun n => fderiv ℝ (f n) 0) (fun i => Pi.single (index i) 1)
    a w hw hi hc lim

theorem eventual_images (f : ℕ → (ι → ℝ) → E) (index : κ → ι)
    (a : κ → E) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hi : LinearIndependent ℝ a)
    (hc : Fintype.card κ = Module.finrank ℝ E)
    (lim : ∀ i, Tendsto (fun n => fderiv ℝ (f n) 0 (Pi.single (index i) 1))
        atTop (𝓝 (w i • a i)))
    (smooth : ∀ᶠ n in atTop, ContDiffAt ℝ 1 (f n) 0) :
    ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r < δ ∧ IsOpen (f n '' box ι r) ∧ (f n '' box ι r).Nonempty := by
  filter_upwards [eventual_submersion f index a w hw hi hc lim, smooth] with n hn hg
  intro δ hδ
  exact small_positive_image hg hn hδ

end JointInterior