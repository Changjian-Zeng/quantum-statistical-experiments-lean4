import PinRevSpanResult
import PinOrdLimitPowerResult
import PinTableKraus
import PinDiffWord

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real PinOrd PinRev Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    {V W : Sq ((Fin n → D) × (Fin n → D))} {δ s c ρ β ε H : ℝ}

theorem window_frequency (h : PinRev.Window n (δ/3*n) V) (m : V*W = W) (x : ℝ) :
    DiffFrequency (unravel (x • W)) (δ*n) := by
  intro U hu j a b i t
  let R : Rot D := ⟨U,hu,mul_eq_one_comm.mp hu⟩
  have f : 3*(δ/3*n) < |(CongruentForms.wordType a i : ℝ) - CongruentForms.wordType b i| :=
    lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [← unfold_tile]
  change (pairRep n R * (x • W)) (a,b) j = 0
  rw [Matrix.mul_smul,← m,← Matrix.mul_assoc,Matrix.smul_apply,Matrix.mul_apply]
  simp only [fun k => h.band R i (a,b) k f,zero_mul,Finset.sum_const_zero,smul_zero]

theorem window_trace {P T σ : Sq D} (p : IsQuantumState P) (u : IsQuantumState σ)
    (h : Projector T) (a : σ ≤ exp (ε*n) • P)
    (b : 1 - exp (-c*n) ≤ (P*T).trace.re) (e : exp ((ε-c)*n) ≤ ρ) :
    1 - ρ ≤ (σ*T).trace.re := by
  have r := PinRev.trace_mono a (Matrix.le_iff.mp h.bound)
  rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_sub,
    Complex.sub_re,Complex.sub_re,u.2,p.2,Complex.one_re] at r
  rw [show (ε-c)*(n:ℝ) = ε*n + -c*n by ring,exp_add] at e
  linarith only [r,e,mul_le_mul_of_nonneg_left b (exp_pos (ε*n)).le]

theorem window_decay (h : c < 0) (r : 0 < ρ) : ∀ᶠ n : ℕ in atTop, exp (c*n) ≤ ρ := by
  filter_upwards [poly_scale 0 ρ⁻¹ (neg_pos.mpr h)] with n hn
  rw [pow_zero,mul_one,neg_mul,exp_neg] at hn
  exact (inv_le_inv₀ r (exp_pos _)).mp hn

end StateWindow
#print axioms StateWindow.window_frequency
#print axioms StateWindow.window_trace
#print axioms StateWindow.window_decay
