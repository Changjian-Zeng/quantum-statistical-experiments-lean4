import FactorOrder

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

def unitFactor {L : Type} (w : L → ℝ) (c : ℝ) (i : L) : Sq Unit :=
  exp (-w i * log c / 2) • (1:Sq Unit)

theorem gauge_unit (s : ℝ) : gauge s (1:Sq Unit) = 1 := by
  obtain ⟨S,_,p,st,_,_⟩ := unit_spectrum (Matrix.PosSemidef.one (n := Unit))
  have e : binEval S (fun _ => 1) = 1 := by simpa [binEval] using p.total
  rw [← e,gauge_eval p st (fun _ => zero_le_one)]
  simp [momentSize]

theorem unit_le {L : Type} {w : L → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (wp : ∃ i, 0 < w i ∧ w i < 1) (p : Across w (unitFactor w a) (unitFactor w b)) :
    a ≤ b := by
  obtain ⟨i,lo,hi⟩ := wp
  obtain ⟨Φ,hΦ⟩ := p
  have eq : Φ.apply 1 = 1 := by
    have tr : (Φ.apply 1).trace = (1:Sq Unit).trace := by
      rw [CPTPMap.apply,CPMap.apply,Matrix.trace_sum]
      simp only [Matrix.mul_one]
      simp_rw [Matrix.trace_mul_comm (Φ.kraus _)]
      rw [← Matrix.trace_sum,Φ.trace_preserving]
    ext ⟨⟩ ⟨⟩ : 1
    simpa [Matrix.trace] using tr
  have calcUnit (c : ℝ) :
      gauge (w i) (unitFactor w c i * 1 * (unitFactor w c i)ᴴ) = exp (-w i * log c) := by
    rw [unitFactor,Matrix.mul_one,conjTranspose_smul,star_trivial,conjTranspose_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,← exp_add,add_halves,
      gauge_scale (exp_pos _).le Matrix.PosSemidef.one hi,gauge_unit,mul_one]
  have le := ((hΦ i).plain hi 1 Matrix.PosSemidef.one).1 lo
  rw [eq,calcUnit,calcUnit,mul_zero,exp_zero,one_mul,exp_le_exp] at le
  apply (log_le_log_iff ha hb).mp
  by_contra! h
  exact le.not_gt (mul_lt_mul_of_neg_left h (neg_neg_of_pos lo))

theorem gauge_origin {D : Type} [Fintype D] [DecidableEq D] (s : ℝ) :
    gauge s (0:Sq D) = (0:ℝ) ^ (1-s) := by
  by_cases hs : s = 1
  · simp [gauge,hs]
  obtain ⟨S,_,p,_,_,_⟩ := unit_spectrum (show (0:Sq D).PosSemidef from Matrix.PosSemidef.zero)
  have e : binEval S (fun _ => 0) = 0 := by simp [binEval]
  have nz : (1-s)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hs))
  rw [gauge,← e,mass_eval p (fun _ => le_rfl)]
  simp [zero_rpow nz,binEval]

theorem empty_across {L D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [IsEmpty D] (w : L → ℝ) (A : L → Sq D) (B : L → Sq O) : Across w A B := by
  let R : Empty → Matrix O D ℂ := fun _ => 0
  have hr : ∑ j, (R j)ᴴ * R j = 1 := by ext x; exact isEmptyElim x
  refine ⟨kraus_channel R hr,?_⟩
  intro i I fi di T _
  have e : T = 0 := by ext x; exact isEmptyElim x
  simp only [e,amp_sum,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero,
    mul_zero,exp_zero,one_mul,gauge_origin]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

end JointGrid
#print axioms JointGrid.unitFactor
#print axioms JointGrid.gauge_unit
#print axioms JointGrid.unit_le
#print axioms JointGrid.gauge_origin
#print axioms JointGrid.empty_across
