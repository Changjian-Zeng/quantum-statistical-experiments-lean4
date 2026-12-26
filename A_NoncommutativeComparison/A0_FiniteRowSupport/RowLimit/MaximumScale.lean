import MaximumRatio
import TransformMinor

noncomputable section
namespace RowMaximum
open QuantumCommon RowLists ListSpectrum RowCompare RowTransform Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {T : Type} {X : Table T}

namespace Scale

variable (p : Scale X)
theorem same_mass {A B : System X} (e : totalMass A = totalMass B) :
    p.reading A - p.reading B = p.v A - p.v B := by
  rw [p.relative,p.normalized A B e,p.normalized B A e.symm]

theorem reading_mono {A B : System X} (h : reaches A B) : p.reading A ≤ p.reading B := by
  have e : totalMass A = totalMass B := by
    revert h
    exact Quotient.inductionOn₂ A B fun _ _ k => funext (mass_eq k)
  rw [← sub_nonpos,p.same_mass e,sub_nonpos]
  exact p.mono h

theorem reading_law (A : Laws X) : p.reading (record A) = p.v (record A) := by
  have e := p.same_mass ((total_lift A).trans (total_one X).symm)
  have b := p.mul 1 1
  rw [one_mul] at b
  rw [p.reading_one] at e
  linarith

end Scale

variable [Fintype T] {f : Table T → ℝ}
def selected (hx : shared X) (hf : Stable X f) (hp : PeakRule X f) : Scale X where
  U := record ⟨X,domain_origin hx⟩
  v := score f
  norm := total_lift _
  unit := by rw [score_record hf.toNormalized];exact hf.unit
  mul := score_prod hf.toNormalized hx
  join := peak_sum hx hf hp
  mono := score_mono hf.toNormalized
  large := peak_large hx hf hp

theorem selected_eq (hx : shared X) (hf : Stable X f) (hp : PeakRule X f)
    {Y : Table T} (hy : Y ∈ domain X) :
    (selected hx hf hp).reading (lift X Y hy) = f Y :=
  ((selected hx hf hp).reading_law ⟨Y,hy⟩).trans (score_record hf.toNormalized ⟨Y,hy⟩)

end RowMaximum