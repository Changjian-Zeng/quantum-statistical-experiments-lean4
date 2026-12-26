import QuantumCommon.RiskTotal
import QuantumCommon.RiskBranch
import QuantumCommon.PairInstrument

/-! A complete instrument followed by an isometric readout preserves total mass. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {F O : Type} [Fintype F] [Fintype O] {d : ℕ}

variable [DecidableEq F] {K : Fin d → Fin d → Matrix (Fin 2) F ℂ}
    {w : Fin d → F → ℂ} {V : Fin d → Fin d → Matrix O (Fin 2) ℂ}

theorem risk_law (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (hx : ∀ i, ∑ t, ‖x i t‖^2 = 1) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hk : instrumentComplete K w) (hv : ∀ i j, (V i j)ᴴ * V i j = 1) :
    let T := riskJoin (fun i j => branchLaw x p (V i j * K i j))
      (fun i => prefixEnergy x p (w i))
    (∀ t, 0 ≤ T t) ∧ ∑ t, T t = 1 := by
  intro T
  constructor
  · intro t
    cases t <;> simp only [T, riskJoin, Sum.elim_inl, Sum.elim_inr, branchLaw, prefixEnergy] <;>
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  · have he (i j) : (V i j * K i j)ᴴ * (V i j * K i j) = (K i j)ᴴ * K i j := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V i j)ᴴ,
        hv, Matrix.one_mul]
    unfold instrumentComplete at hk
    simp only [T, riskJoin, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr, risk_branch_sum, he, ← prefix_energy_trace]
    simp only [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul]
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, hk, Matrix.one_mul]
    simp only [trace_sum, trace_smul, smul_eq_mul, vecProj_trace, ← Complex.ofReal_sum,
      hx, Complex.ofReal_one, mul_one, Complex.one_re, hs]

end QuantumCommon


