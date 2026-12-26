import SpliceAdjust

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


omit [DecidableEq I] in
theorem quadratic_gap (hx : X.PosSemidef) (hy : Y.PosSemidef) (n : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) :
    ∃ v : I → ℂ, (star v ⬝ᵥ Y *ᵥ v).re < (star v ⬝ᵥ X *ᵥ v).re := by
  by_contra! p
  have m : (Y-X).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hy.isHermitian.sub hx.isHermitian) fun v => ?_
    rw [sub_mulVec,dotProduct_sub,sub_nonneg]
    exact Complex.le_def.mpr ⟨p v,((Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg v)).2.symm.trans
      (Complex.nonneg_iff.mp (hy.dotProduct_mulVec_nonneg v)).2)⟩
  exact n (sub_eq_zero.mp (m.trace_eq_zero_iff.mp (by rw [trace_sub,ty,tx,sub_self]))).symm

theorem probe_exists (hx : X.PosSemidef) (hy : Y.PosSemidef) (n : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) :
    ∃ (E : Matrix I I ℂ) (p q : ℝ), Probe X Y E p q := by
  obtain ⟨v,g⟩ := quadratic_gap hx hy n tx ty
  let D := vecMulVec v (star v)
  let c := D.trace.re + 1
  have hd : D.PosSemidef := posSemidef_vecMulVec_self_star v
  have cp : 0 < c := add_pos_of_nonneg_of_pos (Complex.nonneg_iff.mp hd.trace_nonneg).1 one_pos
  have a (Z : Matrix I I ℂ) (hz : Z.PosSemidef) :
      (Z * (c⁻¹ • D)).trace = ((c⁻¹ * (star v ⬝ᵥ Z *ᵥ v).re : ℝ) : ℂ) := by
    have t : star v ⬝ᵥ Z *ᵥ v = ((star v ⬝ᵥ Z *ᵥ v).re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hz.dotProduct_mulVec_nonneg v)).2.symm
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.ofReal_mul]
    unfold D
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,t,Complex.ofReal_re]
  refine ⟨c⁻¹ • D,_,_,(hd.smul (inv_pos.mpr cp).le).nonneg,?_,
    mul_lt_mul_of_pos_left g (inv_pos.mpr cp),a X hx,a Y hy⟩
  have u := trace_bound hd (show D.trace.re ≤ c by unfold c; linarith)
  simpa only [inv_smul_smul₀ cp.ne'] using smul_le_smul_of_nonneg_left u (inv_pos.mpr cp).le

theorem finite_return {D : J → J → Matrix I I ℂ} {A B : J → J → Matrix O O ℂ}
    {a b : J → ℝ} [Nonempty J]
    (P : ∀ j k, Piece X Y (D j k) (A j k) (B j k))
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) (bx : Balanced X a D A) (by' : Balanced Y b D B)
    {p q d : ℝ} (pr : Probe X Y E p q)
    (cap : ∀ k, d • (1 : Matrix I I ℂ) ≤ 1 - ∑ j, D k j)
    (first : ∀ k, 0 ≤ d • V + increase p q (deficit a A U V k) (deficit b B V V k))
    (second : ∀ k, 0 ≤ d • V + decrease p q (deficit a A U V k) (deficit b B V V k)) :
    HasClassicalReturn X Y U V := by
  apply apply_deficit P ha hb tx ty tu tv bx by'
  intro k
  exact adjust pr tx ty hv tv (trace_deficit tv _ _ _) (trace_deficit tv _ _ _)
    (cap k) (first k).posSemidef (second k).posSemidef

end FlagSplice
