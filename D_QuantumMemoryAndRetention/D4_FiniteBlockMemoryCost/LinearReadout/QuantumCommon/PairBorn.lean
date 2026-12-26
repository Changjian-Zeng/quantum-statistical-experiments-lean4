import QuantumCommon.PairJoint
import QuantumCommon.RiskLaw
import QuantumCommon.OrderedState

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {O : Type} [Fintype F]

def bornLaw (P : Matrix F F ℂ) (K : Fin d → Fin d → Matrix (Fin 2) F ℂ)
    (w : Fin d → F → ℂ) (V : Fin d → Fin d → Matrix O (Fin 2) ℂ) :=
  riskJoin (fun i j t => (((V i j * K i j) * P * (V i j * K i j)ᴴ) t t).re)
    (fun i => (vecProj (w i) * P).trace.re)

theorem born_resolve (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (K : Fin d → Fin d → Matrix (Fin 2) F ℂ)
    (w : Fin d → F → ℂ) (V : Fin d → Fin d → Matrix O (Fin 2) ℂ) :
    bornLaw (spectralState x p) K w V = instrumentLaw x p K w V := by
  simp only [bornLaw, instrumentLaw, spectralState, risk_branch_apply, Complex.ofReal_re,
    prefix_energy_trace]

variable [Fintype O] [DecidableEq F]
    {K : Fin d → Fin d → Matrix (Fin 2) F ℂ} {w : Fin d → F → ℂ}
    {V : Fin d → Fin d → Matrix O (Fin 2) ℂ}

theorem born_total (P : Matrix F F ℂ)
    (hk : instrumentComplete K w) (hv : ∀ i j, (V i j)ᴴ * V i j = 1) :
    ∑ t, bornLaw P K w V t = P.trace.re := by
  have he (i j) : (V i j * K i j)ᴴ * (V i j * K i j) = (K i j)ᴴ * K i j := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V i j)ᴴ, hv, Matrix.one_mul]
  have ht (L : Matrix O F ℂ) : ∑ t, ((L * P * Lᴴ) t t).re = (Lᴴ * L * P).trace.re := by
    rw [← Complex.re_sum]
    change (L * P * Lᴴ).trace.re = _
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  simp only [bornLaw, riskJoin, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr, ht, he]
  unfold instrumentComplete at hk
  have h := congrArg (fun M : Matrix F F ℂ => (M * P).trace.re) hk
  simpa only [Matrix.add_mul,Matrix.sum_mul,trace_add,trace_sum,Complex.add_re,Complex.re_sum,
    Matrix.one_mul] using h

omit [Fintype O] in
theorem born_nonneg {P : Matrix F F ℂ} (hp : P.PosSemidef)
    (K : Fin d → Fin d → Matrix (Fin 2) F ℂ)
    (w : Fin d → F → ℂ) (V : Fin d → Fin d → Matrix O (Fin 2) ℂ) :
    ∀ t, 0 ≤ bornLaw P K w V t := by
  intro t
  cases t with
  | inl t =>
    exact (Complex.le_def.mp
      ((hp.mul_mul_conjTranspose_same (V t.1.1 t.1.2 * K t.1.1 t.1.2)).diag_nonneg (i := t.2))).1
  | inr i =>
    exact (Complex.le_def.mp (positive_trace_product (vecProj_posSemidef (w i)) hp).1).1

end QuantumCommon
