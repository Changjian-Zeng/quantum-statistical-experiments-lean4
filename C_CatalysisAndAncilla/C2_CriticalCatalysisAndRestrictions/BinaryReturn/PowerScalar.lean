import PowerExclusive

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1650000

variable {O : Type} [Fintype O] [DecidableEq O]
  {A S G : Matrix O O ℂ}

theorem trace_product (g : G.PosSemidef) (a : A.PosSemidef) : 0 ≤ (G*A).trace := by
  have k := (a.mul_mul_conjTranspose_same (CFC.sqrt G)).trace_nonneg
  rwa [trace_mul_cycle,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ g.nonneg] at k

def Minimum (G S : Matrix O O ℂ) : Prop :=
  ∀ A : Matrix O O ℂ, A.PosSemidef → A.trace = 1 →
    ∀ c : ℝ, 0 ≤ c → A ≤ c • S → 1 ≤ (G*A).trace.re

theorem homogeneous (g : G.PosSemidef) (m : Minimum G S) (a : A.PosSemidef)
    {c : ℝ} (p : 0 ≤ c) (e : A ≤ c • S) : A.trace ≤ (G*A).trace := by
  have h := Complex.nonneg_iff.mp a.trace_nonneg
  rcases h.1.eq_or_lt with z|q
  · have u := a.trace_eq_zero_iff.mp (Complex.ext z.symm h.2.symm)
    simp [u]
  have b : (A.trace.re⁻¹ • A).trace = 1 := by
    rw [trace_smul,Complex.real_smul,Complex.ofReal_inv]
    exact inv_mul_eq_one₀ (Complex.ofReal_ne_zero.mpr q.ne') |>.mpr (Complex.ext rfl h.2)
  have t := m _ (a.smul (inv_pos.mpr q).le) b (A.trace.re⁻¹*c)
    (mul_nonneg (inv_pos.mpr q).le p) (by
      rw [mul_smul]
      exact smul_le_smul_of_nonneg_left e (inv_pos.mpr q).le)
  rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    le_inv_mul_iff₀ q,mul_one] at t
  exact Complex.le_def.mpr ⟨t,h.2.symm.trans (Complex.nonneg_iff.mp (trace_product g a)).2⟩

theorem scalar_on_support (s : S.PosSemidef) (g : G.PosSemidef)
    (eq : (G*S).trace.re = S.trace.re) (m : Minimum G S) :
    S * G * S = S * S := by
  let F := CFC.sqrt S
  have adj : Fᴴ = F := (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  have ff : F * F = S := CFC.sqrt_mul_sqrt_self _ s.nonneg
  have p : (F*G*F - S).PosSemidef := by
    have hj := (g.mul_mul_conjTranspose_same F).isHermitian
    rw [adj] at hj
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hj.sub s.isHermitian) ?_
    intro v
    let P := vecMulVec v (star v)
    have hp : P.PosSemidef := posSemidef_vecMulVec_self_star v
    have t := conjugate_order _ _ (trace_bound hp le_rfl) F
    rw [adj,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ff] at t
    have b := hp.mul_mul_conjTranspose_same F
    rw [adj] at b
    have z := homogeneous g m b (Complex.nonneg_iff.mp hp.trace_nonneg).1 t
    have k : 0 ≤ ((F*G*F-S)*P).trace := by
      rw [Matrix.sub_mul,trace_sub,sub_nonneg]
      rw [trace_mul_cycle F P,ff,← Matrix.mul_assoc G,← Matrix.mul_assoc G,trace_mul_cycle] at z
      simpa only [Matrix.mul_assoc] using z
    rw [show P = vecMulVec v (star v) from rfl,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at k
    exact k
  have z : F * G * F = S := by
    apply sub_eq_zero.mp
    apply p.trace_eq_zero_iff.mp
    rw [trace_sub,trace_mul_cycle,ff,trace_mul_comm,sub_eq_zero]
    exact Complex.ext eq ((Complex.nonneg_iff.mp (trace_product g s)).2.symm.trans
      (Complex.nonneg_iff.mp s.trace_nonneg).2)
  calc
    _ = F*(F*G*F)*F := by rw [← Matrix.mul_assoc F,← Matrix.mul_assoc F,ff,Matrix.mul_assoc _ F,ff]
    _ = _ := by rw [z,← ff]; simp only [Matrix.mul_assoc]

end FlagPowers
