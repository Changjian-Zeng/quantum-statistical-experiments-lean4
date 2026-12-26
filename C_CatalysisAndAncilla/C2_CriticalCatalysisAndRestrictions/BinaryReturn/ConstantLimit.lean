import ConstantBound

noncomputable section
namespace FlagConstant
open Real Matrix QuantumFlags FlagSlopes FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X : Matrix I I ℂ} {U V : Matrix O O ℂ} {δ : ℝ}

omit [DecidableEq O] in
theorem shifted_pos (m : Instrument I O) (hx : X.PosSemidef) (s : ℝ) :
    (m.shifted X s).PosSemidef :=
  (Finset.sum_nonneg fun j _ =>
    ((hx.mul_mul_conjTranspose_same (m.K j)).smul (exp_pos (s*m.move j)).le).nonneg).posSemidef

theorem center_upper (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (p : (CFC.abs (U - U.trace.re • V)).trace.re / 2 ≤ δ) :
    U ≤ δ • (1 : Matrix O O ℂ) + U.trace.re • V := by
  have t := Complex.nonneg_iff.mp hu.trace_nonneg
  have b : (U - U.trace.re • V).trace = 0 := by
    rw [trace_sub,trace_smul,tv,Complex.real_smul,mul_one,sub_eq_zero]
    exact Complex.ext rfl t.2.symm
  obtain ⟨A,B,e,ha,hb,ta,_⟩ := trace_parts _
    (hu.isHermitian.sub (hv.smul t.1).isHermitian) b
  rw [← sub_le_iff_le_add,e]
  exact (sub_le_self A hb.nonneg).trans (trace_bound ha (ta.le.trans p))

theorem estimate (hx : X.PosSemidef) (tx : X.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : WeakAt X X U V V 0) {r : ℝ} (p : 0 < r) :
    U ≤ V + (3*r + 3*r^2) • (1 : Matrix O O ℂ) := by
  obtain ⟨m,_,a,b,c,d⟩ := h (r^2) (sq_pos_of_pos p)
  have z := m.trace_formula X tx 0
  simp only [zero_mul,add_zero] at z
  rw [Instrument.centered,z,one_smul,sub_sub_sub_cancel_right] at a
  rw [zero_sub,Instrument.centered,sub_self,sub_zero] at c
  rw [zero_sub] at d
  have e := shifted_bound m hx tx p b d
  have g := center_upper (shifted_pos m hx (-1)) hv tv c
  have t : (m.shifted X 0).trace = 1 :=
    Complex.ext z (Complex.nonneg_iff.mp (shifted_pos m hx 0).trace_nonneg).2.symm
  have v := sub_le_iff_le_add.mp (order_bounds hu (shifted_pos m hx 0) (t.trans tu.symm) a).1
  have k : (m.shifted X (-1)).trace.re ≤ 1+r^2 := by
    rw [m.trace_formula X tx]
    linarith only [(abs_le.mp d).1]
  have j := smul_le_smul_of_nonneg_right k hv.nonneg
  rw [add_smul,one_smul] at j
  have b' := smul_le_smul_of_nonneg_left (trace_bound hv (show V.trace.re ≤ 1 by
    rw [tv,Complex.one_re])) (sq_nonneg r)
  rw [one_smul] at b'
  have a' := g.trans (add_le_add le_rfl (j.trans (add_le_add le_rfl b')))
  have f := (sub_le_iff_le_add.mp e).trans (add_le_add le_rfl a')
  refine (v.trans (add_le_add f le_rfl)).trans_eq ?_
  rw [add_smul,show 3*r^2 = r^2+r^2+r^2 by ring,add_smul,add_smul]
  abel

theorem weak_equal (hx : X.PosSemidef) (tx : X.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : WeakAt X X U V V 0) : U = V := by
  have a : Tendsto (fun r : ℝ => V + (3*r + 3*r^2) • (1 : Matrix O O ℂ))
      (𝓝[>] 0) (𝓝 V) := by
    have b : Continuous (fun r : ℝ => V + (3*r + 3*r^2) • (1 : Matrix O O ℂ)) := by
      fun_prop
    simpa [ContinuousWithinAt] using b.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have c : U ≤ V := by
    apply ge_of_tendsto a
    filter_upwards [self_mem_nhdsWithin] with r p
    exact estimate hx tx hu hv tu tv h p
  exact (sub_eq_zero.mp ((sub_nonneg.mpr c).posSemidef.trace_eq_zero_iff.mp
    (by rw [trace_sub,tv,tu,sub_self]))).symm

end FlagConstant
