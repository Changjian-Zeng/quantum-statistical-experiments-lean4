import PowerEquivalence

noncomputable section
namespace AngleExponent
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s P β c b : ℝ}

variable {R : Type} [Fintype R] {x u : Bool → ℂ} {K : R → Matrix (Bool × O) (I × Bool) ℂ}

omit [DecidableEq I] in
theorem measured_sum (h : applyFamily K (X ⊗ₖ ray x) = c • (ray u ⊗ₖ U))
    (e : rayInner u u = 1) (G : Matrix O O ℂ) :
    ∑ r, value G u (branch X x (K r)) = c*(G*U).trace.re := by
  have l := congrArg (value G u) h
  have t := value_ray G U e
  simp only [value] at t
  simpa only [branch,applyFamily,value,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,trace_sum,trace_smul,Complex.real_smul,Complex.re_sum,
    Complex.re_ofReal_mul,t] using l

omit [DecidableEq I] in
theorem image_range (hx : X.PosSemidef)
    (h : applyFamily K (X ⊗ₖ ray x) = c • (ray u ⊗ₖ U))
    (e : rayInner u u = 1) (hu : U.PosSemidef) (p : c ≤ 1) (l : U ≤ S)
    (r : R) : lands S u (branch X x (K r)) := by
  have a := hx.kronecker (posSemidef_vecMulVec_self_star x)
  let B := branch X x (K r)
  have pos : B.PosSemidef := a.mul_mul_conjTranspose_same _
  have t : B ≤ applyFamily K (X ⊗ₖ ray x) := Finset.single_le_sum
    (fun i _ => (a.mul_mul_conjTranspose_same (K i)).nonneg) (Finset.mem_univ r)
  rw [h,← FlagAngles.expand] at t
  have v := conjugate_order _ _ ((smul_le_smul_of_nonneg_right p hu.nonneg).trans
    (smul_le_smul_of_nonneg_left l zero_le_one)) (rayOut O u)
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul] at v
  have iso : (rayOut O u)ᴴ * rayOut O u = 1 := by rw [rayOut_inner,e,one_smul]
  obtain ⟨f,l,k⟩ := corner pos _ iso (t.trans v)
  rw [FlagAngles.expand] at f
  exact ⟨_,_,l,one_pos,k,f⟩

omit [DecidableEq I] in
theorem success_sum (hy : Y.PosSemidef) (h : H.PosSemidef)
    (a : applyFamily K (X ⊗ₖ ray x) = c • (ray north ⊗ₖ U))
    (z : applyFamily K (Y ⊗ₖ ray north) = (0:ℝ) • (ray u ⊗ₖ V))
    (e : rayInner u u = 1) (G : Matrix O O ℂ) :
    ∑ r, FlagPowers.score s (value G north (branch X x (K r)))
      (value H u (branch Y north (K r))) =
      if s = 0 then c*(G*U).trace.re else 0 := by
  by_cases t : s = 0
  · simp only [FlagPowers.score,t,ite_true,measured_sum a north_unit G]
  have b := measured_sum z e H
  rw [zero_mul] at b
  have p (r) : value H u (branch Y north (K r)) = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => value_pos h ((hy.kronecker
      (posSemidef_vecMulVec_self_star north)).mul_mul_conjTranspose_same (K i)))).mp b r
        (Finset.mem_univ _)
  simp [FlagPowers.score,t,p,Real.zero_rpow t]

omit [DecidableEq I] in
theorem failure_sum (hx : X.PosSemidef) (hy : Y.PosSemidef) (g : G.PosSemidef) (h : H.PosSemidef)
    (p : 0 ≤ s) (q : s < 1) (d : ℝ)
    (a : applyFamily K (X ⊗ₖ ray x) = c • (ray north ⊗ₖ V))
    (a' : applyFamily K (Y ⊗ₖ ray north) = (1:ℝ) • (ray north ⊗ₖ V)) :
    ∑ r, FlagPowers.score s (value G north (branch X x (K r))) (value H north (branch Y north (K r))) ≤
      exp (s*d)*(c*(G*V).trace.re) + exp ((s-1)*d)*(H*V).trace.re := by
  have z := measured_sum a' north_unit H
  rw [one_mul] at z
  rw [← measured_sum a north_unit G,← z,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => score_le p q ?_ ?_ _
  · exact value_pos g ((hx.kronecker (posSemidef_vecMulVec_self_star x)).mul_mul_conjTranspose_same _)
  exact value_pos h ((hy.kronecker (posSemidef_vecMulVec_self_star north)).mul_mul_conjTranspose_same _)

def test (I : Type) [DecidableEq I] := (1 : Matrix I I ℂ) ⊗ₖ ray north

theorem test_pos (I : Type) [Fintype I] [DecidableEq I] : (test I).PosSemidef :=
  PosSemidef.one.kronecker (posSemidef_vecMulVec_self_star north)

theorem test_rest (I : Type) [Fintype I] [DecidableEq I] : (1-test I).PosSemidef := by
  let v : Bool → ℂ := fun j => if j then 1 else 0
  have a : 1 - ray north = ray v := by
    ext i j
    cases i <;> cases j <;> simp [v,north,ray,vecMulVec_apply]
  have h := (PosSemidef.one : (1:Matrix I I ℂ).PosSemidef).kronecker
    (show (ray v).PosSemidef from posSemidef_vecMulVec_self_star _)
  have r : (1:Matrix I I ℂ) ⊗ₖ ray v = 1 - test I := by
    rw [eq_sub_iff_add_eq,test,← kronecker_add,← a,sub_add_cancel,one_kronecker_one]
  rwa [r] at h

theorem north_probability (tx : X.trace = 1) :
    ((X ⊗ₖ ray north)*test I).trace = 1 := by
  rw [test,← mul_kronecker_mul,trace_kronecker,Matrix.mul_one,tx,one_mul]
  simp [ray,trace,Matrix.mul_apply,vecMulVec_apply,north]

theorem test_probability (tx : X.trace = 1) (c : ℝ) :
    ((X ⊗ₖ ray (south c))*test I).trace = ((c^2:ℝ):ℂ) := by
  rw [test,← mul_kronecker_mul,trace_kronecker,Matrix.mul_one,tx,one_mul]
  simp [ray,trace,Matrix.mul_apply,vecMulVec_apply,south,north,pow_two]

theorem reset_on_test {D : Matrix (I × Bool) (I × Bool) ℂ}
    (p : D.PosSemidef) (a : U.PosSemidef) (e : ((X ⊗ₖ ray x)*D).trace = c) :
    applyFamily (reset D (ray north ⊗ₖ U)) (X ⊗ₖ ray x) = c • (ray north ⊗ₖ U) := by
  rw [reset_action (A := ray north ⊗ₖ U) p ((posSemidef_vecMulVec_self_star _).kronecker a),e]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

end AngleExponent
