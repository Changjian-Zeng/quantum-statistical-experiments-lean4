import QuantumSpectral.MeetPinKernel

/-! A unitary symmetry of the extra label descends to its enlarged region. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D B M : Space d}

theorem meetPin_trace (hd : D * Dᴴ = 1) (M : Space d) : (meetPin D M).trace.re = M.trace.re := by
  unfold meetPin
  rw [trace_smul,trace_add,trace_mul_cycle,mul_eq_one_comm.mp hd,Matrix.one_mul,
    Complex.smul_re,smul_eq_mul,Complex.add_re]
  ring

theorem meetPin_order (hd : D * Dᴴ = 1) (db : B * D = D * B) (le : M ≤ B) :
    meetPin D M ≤ B := by
  have t := (Matrix.le_iff.mp le).mul_mul_conjTranspose_same D
  rw [Matrix.mul_sub,Matrix.sub_mul,← db, Matrix.mul_assoc B,hd,Matrix.mul_one] at t
  have s := ((Matrix.le_iff.mp le).add t).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [Matrix.le_iff]
  convert s using 1
  unfold meetPin
  rw [sub_add_sub_comm,smul_sub,← two_smul ℝ B,smul_smul]
  norm_num

theorem meetPin_tilt (pb : B.PosSemidef) (db : B * D = D * B) (M : Space d) (h : ℝ) :
    tilt B (meetPin D M) h = meetPin D (tilt B M h) := by
  have e := meet_pair_intertwine pb.isHermitian pb.isHermitian db (-h/2)
  have a := congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(isPSD_matPosRpow pb.isHermitian _).1.eq] at a
  unfold tilt meetPin
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc _ (D * M),
    ← Matrix.mul_assoc _ D,e,Matrix.mul_assoc _ Dᴴ,a]
  simp only [Matrix.mul_assoc]

theorem meetPin_dom (hd : D * Dᴴ = 1) (pb : B.PosSemidef) (db : B * D = D * B)
    (dom : M ∈ bareRegion (flatStates d ∪ {B})) :
    meetPin D M ∈ bareRegion (flatStates d ∪ {B}) := by
  rw [single_dom_iff pb (meetPin_psd D dom.1)]
  rcases (single_dom_iff pb dom.1).mp dom with a|b|⟨h,hi,hs,u⟩
  · exact Or.inl ((meetPin_trace hd M).le.trans a)
  · exact Or.inr (Or.inl (meetPin_order hd db b))
  right
  right
  refine ⟨h,hi,?_,?_⟩
  · have e := meet_pair_intertwine pb.isHermitian pb.isHermitian db 0
    unfold meetPin
    rw [Matrix.mul_smul,Matrix.mul_add,hs,← Matrix.mul_assoc _ (D * M),
      ← Matrix.mul_assoc _ D,e,Matrix.mul_assoc D,hs]
  · rw [meetPin_tilt pb db]
    exact (meetPin_moment hd (tilt_psd pb dom.1 h)
      ((le_div_iff₀ (sub_pos.mpr hi.2)).mpr (by linarith [hi.1]))).trans u

end QuantumSpectral

#print axioms QuantumSpectral.meetPin_trace
#print axioms QuantumSpectral.meetPin_order
#print axioms QuantumSpectral.meetPin_tilt
#print axioms QuantumSpectral.meetPin_dom
