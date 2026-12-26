import TransformDerivation
import RowDifferential

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

open RowSpectrum
variable [Fintype T]

theorem affine_form (hx : shared X) {f : Table T → ℝ} (hf : Stable X f)
    (he : AffineRule X f) :
    ∃ g, basic X g ∧ 0 < g X ∧ ∀ Y ∈ domain X, f Y = g Y / g X := by
  let s := linear hx hf he
  have hd : s.d = 0 := rfl
  obtain ⟨i,hi⟩ := pivot hd
  let _ : Nonempty T := ⟨i⟩
  have eq (Y : Table T) (hy : Y ∈ domain X) :
      derivative s i (lift X Y hy) = f Y := derivative_normal hd i ⟨Y,hy⟩
  have unit : derivative s i (lift X X (domain_origin hx)) = 1 :=
    (eq X _).trans hf.unit
  obtain ⟨w,hw,hz,hp,wit⟩ := RowDifferential.drift_character hx i (derivative s i)
    (derivative_sum hd i) (derivative_prod hd hi) (fun _ _ e => derivative_mono hd i e)
    (fun _ h => derivative_weight hd i h) unit
  exact ⟨drift i w,.inr ⟨i,w,hw,hz,.inr (.inr rfl)⟩,hp,
    fun Y hy => (eq Y hy).symm.trans (wit Y hy)⟩

theorem regular_forms (hx : shared X) {f : Table T → ℝ} (hf : Stable X f)
    (h : AffineRule X f ∨ ∃ c : ℝ, c ≠ 0 ∧ AffineRule X (fun Y => Real.exp (c * f Y))) :
    ∃ g, basic X g ∧ 0 < g X ∧ ∀ Y ∈ domain X, f Y = g Y / g X := by
  rcases h with a|⟨c,hc,he⟩
  · exact affine_form hx hf a
  exact exponential_form hx hf hc he

/-- A single explicit form works simultaneously for every normalized table in the domain. -/
theorem stable_alternative (hx : shared X) {f : Table T → ℝ} (hf : Stable X f) :
    PeakRule X f ∨ ∃ g, basic X g ∧ 0 < g X ∧ ∀ Y ∈ domain X, f Y = g Y / g X := by
  rcases trichotomy hx hf with p|h
  · exact .inl p
  exact .inr (regular_forms hx hf h)

end RowTransform

#print axioms RowTransform.affine_form
#print axioms RowTransform.regular_forms
#print axioms RowTransform.stable_alternative
