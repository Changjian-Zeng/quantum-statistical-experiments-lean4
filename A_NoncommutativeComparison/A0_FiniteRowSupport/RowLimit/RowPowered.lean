import RowDrift

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

def high (i : T) (w : Weights T) (q : ℝ) (X : Table T) :=
  ∑ a, X.row i a * Real.exp (q * shift i w X a)

theorem high_pos (i : T) (w : Weights T) (q : ℝ) (X : Table T) : 0 < high i w q X := by
  obtain ⟨a,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((X.norm i).trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun b _ => mul_nonneg (X.nonneg i b) (Real.exp_pos _).le)
    ⟨a,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (X.nonneg _ _) h.symm) (Real.exp_pos _)⟩

theorem high_product (hx : admits i w X) (hy : admits i w Y) (q : ℝ) :
    high i w q (tensor X Y) = high i w q X * high i w q Y := by
  unfold high
  rw [tensor_sum X Y,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change X.row i a * Y.row i b * Real.exp _ = _
  rcases (X.nonneg i a).eq_or_lt with ha|ha
  · simp [← ha]
  rcases (Y.nonneg i b).eq_or_lt with hb|hb
  · simp [← hb]
  rw [shift_pair hx hy ha hb,mul_add,Real.exp_add]
  ring

theorem high_sum (hx : admits i w X) (hy : admits i w Y) {q : ℝ} (hq : 0 < q)
    {K : Y.I → X.I → ℝ} (p : ∀ b a, 0 ≤ K b a)
    (r : ∀ t b, ∑ a, K b a * X.row t a = Y.row t b) (b : Y.I) :
    Y.row i b * Real.exp (q * shift i w Y b) ≤
      ∑ a, K b a * (X.row i a * Real.exp (q * shift i w X a)) := by
  let L := shift i w Y b
  calc
    _ ≤ Real.exp (q*L) * (Y.row i b * (1-q*L) +
        q * ∑ a, K b a * (X.row i a * shift i w X a)) := by
      have h := mul_le_mul_of_nonneg_left (shift_sum hx hy p r b) hq.le
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (q*L)).le
      dsimp [L] at *
      linarith
    _ = ∑ a, K b a * X.row i a * (Real.exp (q*L) *
        (1 + (q * shift i w X a - q*L))) := by
      rw [← r,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc (K b a) (X.row i a) (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (tangent _ _) (mul_nonneg (p _ _) (X.nonneg _ _))

theorem high_form (h : admits i w X) {q : ℝ} (hq : 0 < q) :
    Form X (fun Y => Real.log (high i w q Y)) := by
  constructor
  · rintro Y hy Z hz ⟨K,p,s,r⟩
    refine Real.log_le_log (high_pos _ _ _ _) ?_
    unfold high
    rw [← push_sum s (fun a => Z.row i a * Real.exp (q * shift i w Z a))]
    exact Finset.sum_le_sum fun b _ => high_sum (admits_domain h hz)
      (admits_domain h hy) hq p r b
  intro Y hy Z hz
  rw [high_product (admits_domain h hy) (admits_domain h hz),
    Real.log_mul (high_pos _ _ _ _).ne' (high_pos _ _ _ _).ne']

end RowSpectrum

#print axioms RowSpectrum.high
#print axioms RowSpectrum.high_pos
#print axioms RowSpectrum.high_product
#print axioms RowSpectrum.high_sum
#print axioms RowSpectrum.high_form
