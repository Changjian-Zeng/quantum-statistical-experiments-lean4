import PinRevSpanWindow
import PinOrdLimitSpectral

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

def normalizer (p z : ℝ) := 1 + p * (exp z - 1)

theorem tilt_pos {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1) (z : ℝ) :
    0 < normalizer p z := by
  unfold normalizer
  rcases hp.eq_or_lt with q|q
  · rw [← q,zero_mul,add_zero]; exact one_pos
  linarith only [hl,mul_pos q (exp_pos z)]

theorem tilt_upper {p z : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1) (hz : |z| ≤ 1) :
    log (normalizer p z) ≤ p * z + z ^ 2 := by
  have q := (abs_le.mp (abs_exp_sub_one_sub_id_le hz)).2
  have e := log_le_sub_one_of_pos (tilt_pos hp hl z)
  unfold normalizer at e ⊢
  linarith only [e,mul_le_mul_of_nonneg_left q hp,mul_le_mul_of_nonneg_right hl (sq_nonneg z)]

def tilt (i : D) (p z : ℝ) : Sq D :=
  Matrix.diagonal (fun j => (exp ((if j = i then z else 0) - log (normalizer p z)) : ℂ))

omit [Fintype D] in
theorem tilt_psd (i : D) (p z : ℝ) : (tilt i p z).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ => Complex.nonneg_iff.mpr ⟨(exp_pos _).le,rfl⟩

theorem diag_unit (hb : IsQuantumState B) (i : D) :
    0 ≤ (B i i).re ∧ (B i i).re ≤ 1 := by
  have a (j : D) : 0 ≤ (B j j).re := (Complex.nonneg_iff.mp (show 0 ≤ B j j from hb.1.diag_nonneg)).1
  have e : ∑ j, (B j j).re = 1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using
      congrArg Complex.re hb.2
  exact ⟨a i,(Finset.single_le_sum (fun j _ => a j) (Finset.mem_univ i)).trans_eq e⟩

theorem tilt_trace (hb : IsQuantumState B) (i : D) (z : ℝ) :
    (tilt i (B i i).re z * B).trace = 1 := by
  let p := (B i i).re
  have pos := tilt_pos (diag_unit hb i).1 (diag_unit hb i).2 z
  have d : B i i = (p:ℂ) := Complex.ext rfl
    (Complex.nonneg_iff.mp (show 0 ≤ B i i from hb.1.diag_nonneg)).2.symm
  let L := (exp (-log (normalizer p z)) : ℂ)
  have b (j : D) :
      tilt i p z j j * B j j =
        L * (B j j + if j = i then (exp z - 1 : ℂ) * (p:ℂ) else 0) := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,tilt,diagonal_apply_eq,ite_eq_left rfl,sub_eq_add_neg,exp_add,
        Complex.ofReal_mul,d]
      unfold L
      ring
    rw [ite_eq_right h,tilt,diagonal_apply_eq,ite_eq_right h,zero_sub,add_zero]
  have e : (tilt i p z * B).trace = ∑ j, tilt i p z j j * B j j := by
    simp only [tilt,Matrix.trace,Matrix.diag_apply,diagonal_apply_eq,diagonal_mul]
  change (tilt i p z * B).trace = 1
  rw [e]
  simp only [b,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,show ∑ j, B j j = 1 from hb.2]
  have k : (normalizer p z:ℂ) = 1 + (exp z - 1 : ℂ) * (p:ℂ) := by
    simp only [normalizer,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [← k]
  unfold L
  rw [Real.exp_neg,exp_log pos,← Complex.ofReal_mul,inv_mul_cancel₀ pos.ne',Complex.ofReal_one]

theorem rotated_state (hb : IsQuantumState B) (U : Rot D) :
    IsQuantumState (U.val * B * U.valᴴ) := by
  refine ⟨hb.1.mul_mul_conjTranspose_same _,?_⟩
  rw [Matrix.trace_mul_cycle,rot_iso,Matrix.one_mul,hb.2]

theorem tilted_state (hb : IsQuantumState B) (U : Rot D) (i : D) (z : ℝ) :
    let p := (U.val * B * U.valᴴ) i i |>.re
    let W := U.val * CFC.sqrt B
    IsQuantumState (Wᴴ * tilt i p z * W) := by
  intro p W
  have k : W * Wᴴ = U.val * B * U.valᴴ := by
    rw [show W = U.val * CFC.sqrt B from rfl,conjTranspose_mul,form_root_self,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (CFC.sqrt B) (CFC.sqrt B),CFC.sqrt_mul_sqrt_self _ hb.1.nonneg]
  refine ⟨(tilt_psd _ _ _).conjTranspose_mul_mul_same _,?_⟩
  rw [Matrix.trace_mul_cycle,k,Matrix.trace_mul_comm,tilt_trace (rotated_state hb U)]

end PinRev
#print axioms PinRev.normalizer
#print axioms PinRev.tilt_pos
#print axioms PinRev.tilt_upper
#print axioms PinRev.tilt
#print axioms PinRev.tilt_psd
#print axioms PinRev.diag_unit
#print axioms PinRev.tilt_trace
#print axioms PinRev.rotated_state
#print axioms PinRev.tilted_state