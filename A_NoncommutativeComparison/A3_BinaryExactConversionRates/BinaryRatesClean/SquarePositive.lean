import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory SlopeForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {B : Fin 2 → Sq G}

omit [DecidableEq G] in
theorem angle_square {A : Sq G} (p : A.PosSemidef) (x : ℝ) :
    atAnglePower A x * atAnglePower A x = atAnglePower A (x + x) := by
  obtain ⟨D, fd, v, P, h, f⟩ := atAngle_power_spec p
  rw [f, f]
  conv_lhs => rhs; rw [atAngleEval]
  conv_rhs => rw [atAngleEval]
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, h.eval_left (h.pos i) (h.eig i), smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (h.pos i), add_div]

theorem half_overlap (hy : ∀ i, IsQuantumState (B i)) :
    atMoment (atKernel B (1/2) (1/2)) (1/2) =
      (atAnglePower (B 0) 1 * atAnglePower (B 1) 1).trace.re := by
  rw [atMoment, show (1:ℝ) / (1/2) = 2 by norm_num,
    atAngle_power_two (Matrix.posSemidef_self_mul_conjTranspose _), atKernel,
    conjTranspose_mul, (atAngle_power_herm (hy 0).1 _).eq, (atAngle_power_herm (hy 1).1 _).eq,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    angle_square (hy 0).1, Matrix.mul_assoc, angle_square (hy 1).1,
    show (1:ℝ)/2 + 1/2 = 1 by norm_num]

theorem half_overlap_lt (hy : ∀ i, IsQuantumState (B i)) (ne : B 0 ≠ B 1) :
    atMoment (atKernel B (1/2) (1/2)) (1/2) < 1 := by
  let T := fun i => atAnglePower (B i) 1
  have sqr (i : Fin 2) : T i * T i = B i := by
    rw [show T i = atAnglePower (B i) 1 from rfl, angle_square (hy i).1,
      one_add_one_eq_two, atAngle_power_two (hy i).1]
  have diff : T 0 - T 1 ≠ 0 := by
    intro h
    exact ne (by rw [← sqr 0, ← sqr 1, sub_eq_zero.mp h])
  have hp := Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (T 0 - T 1)).trace_nonneg
  have pos : 0 < ((T 0 - T 1)ᴴ * (T 0 - T 1)).trace.re := by
    apply hp.1.lt_of_ne
    intro h
    exact diff (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (Complex.ext h.symm hp.2.symm))
  have herm (i : Fin 2) : (T i)ᴴ = T i := (atAngle_power_herm (hy i).1 1).eq
  rw [conjTranspose_sub, herm, herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    sqr, sqr, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm (T 1), (hy 0).2, (hy 1).2,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.one_re] at pos
  rw [half_overlap hy]
  change (T 0 * T 1).trace.re < 1
  linarith

theorem square_positive (hy : ∀ i, IsQuantumState (B i))
    (hny : B 0 * B 1 ≠ 0) (ne : B 0 ≠ B 1) : 0 < atG B (1/2) (1/2) := by
  have t : (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have nz := ((atG_read hy hny).envelope hy t t).ne
  have h := Real.log_neg (atMoment_pos nz (by norm_num : (0:ℝ) < 1/2)) (half_overlap_lt hy ne)
  rw [atG, atSchattenCost, show ((1:ℝ)/2+1/2)/2 = 1/2 by norm_num,
    ite_eq_right (by norm_num : (1:ℝ)/2 ≠ 0)]
  linarith

theorem square_nonempty (Z : Fin 2 → Sq I) (hy : ∀ i, IsQuantumState (B i))
    (hny : B 0 * B 1 ≠ 0) (ne : B 0 ≠ B 1) : (squareValues Z B).Nonempty := by
  have t : (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  exact ⟨_, 1/2, 1/2, t, t, square_positive hy hny ne, rfl⟩

end ArcOrder
#print axioms ArcOrder.angle_square
#print axioms ArcOrder.half_overlap
#print axioms ArcOrder.half_overlap_lt
#print axioms ArcOrder.square_positive
#print axioms ArcOrder.square_nonempty
