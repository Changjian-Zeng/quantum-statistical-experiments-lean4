import RowDrift

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

theorem drift_product (hx : admits i w X) (hy : admits i w Y) :
    drift i w (tensor X Y) = drift i w X + drift i w Y := by
  unfold drift
  rw [tensor_sum X Y]
  calc
    _ = ∑ a, ∑ b, (X.row i a * shift i w X a * Y.row i b +
        X.row i a * (Y.row i b * shift i w Y b)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change X.row i a * Y.row i b * shift i w (tensor X Y) (a,b) = _
      rcases (X.nonneg i a).eq_or_lt with ha|ha
      · simp [← ha]
      rcases (Y.nonneg i b).eq_or_lt with hb|hb
      · simp [← hb]
      rw [shift_pair hx hy ha hb]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Y.norm,mul_one]
      rw [← Finset.sum_mul,X.norm,one_mul]

theorem drift_form (h : admits i w X) : Form X (drift i w) := by
  refine ⟨?_,fun _ hy _ hz => drift_product (admits_domain h hy) (admits_domain h hz)⟩
  rintro Y hy Z hz ⟨K,p,s,r⟩
  unfold drift
  rw [← push_sum s (fun a => Z.row i a * shift i w Z a)]
  exact Finset.sum_le_sum fun b _ => shift_sum (admits_domain h hz)
    (admits_domain h hy) p r b

end RowSpectrum

#print axioms RowSpectrum.drift_product
#print axioms RowSpectrum.drift_form
