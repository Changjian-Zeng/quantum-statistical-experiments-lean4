import PowerReset

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1650000

variable {I O R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype R] {X Y : Matrix I I ℂ} {A S G H V : Matrix O O ℂ}
  {s P θ : ℝ}

def read (G : Matrix O O ℂ) (X : Matrix I I ℂ) (K : Matrix (Bool × O) (I × Bool) ℂ) :=
  value G north (branch X north K)

omit [DecidableEq I] in
theorem read_pos (g : G.PosSemidef) (hx : X.PosSemidef)
    (K : Matrix (Bool × O) (I × Bool) ℂ) : 0 ≤ read G X K :=
  value_pos g ((hx.kronecker (posSemidef_vecMulVec_self_star north)).mul_mul_conjTranspose_same K)

omit [DecidableEq I] in
theorem read_sum {K : R → Matrix (Bool × O) (I × Bool) ℂ}
    (h : applyFamily K (X ⊗ₖ ray north) = θ • (ray north ⊗ₖ A)) (G : Matrix O O ℂ) :
    ∑ r, read G X (K r) = θ*(G*A).trace.re := by
  have l := congrArg (value G north) h
  have t := value_ray G A north_unit
  simp only [value] at t
  simpa only [read,branch,applyFamily,value,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,trace_sum,trace_smul,Complex.real_smul,Complex.re_sum,
    Complex.re_ofReal_mul,t] using l

omit [DecidableEq I] in
theorem read_range {K : R → Matrix (Bool × O) (I × Bool) ℂ}
    (hx : X.PosSemidef) (h : applyFamily K (X ⊗ₖ ray north) = θ • (ray north ⊗ₖ A))
    (hs : S.PosSemidef) (c : ℝ) (q : 0 ≤ c) (e : θ • A ≤ c • S)
    (r : R) : lands S north (branch X north (K r)) := by
  have p := hx.kronecker (posSemidef_vecMulVec_self_star north)
  let B := branch X north (K r)
  have pos : B.PosSemidef := p.mul_mul_conjTranspose_same _
  have t : B ≤ applyFamily K (X ⊗ₖ ray north) := Finset.single_le_sum
    (fun i _ => (p.mul_mul_conjTranspose_same (K i)).nonneg) (Finset.mem_univ r)
  rw [h,← FlagAngles.expand] at t
  have g := e.trans (smul_le_smul_of_nonneg_right (show c ≤ c+1 by linarith) hs.nonneg)
  have v := conjugate_order _ _ g (rayOut O north)
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul] at v
  have iso : (rayOut O north)ᴴ * rayOut O north = 1 := by rw [rayOut_inner,north_unit,one_smul]
  obtain ⟨f,l,k⟩ := corner pos _ iso (t.trans v)
  rw [FlagAngles.expand] at f
  exact ⟨_,_,l,by linarith,k,f⟩

omit [DecidableEq I] in
theorem failure {K : R → Matrix (Bool × O) (I × Bool) ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (g : G.PosSemidef) (h : H.PosSemidef) (p : 0 ≤ s) (q : s < 1)
    (x : applyFamily K (X ⊗ₖ ray north) = (1-θ) • (ray north ⊗ₖ V))
    (y : applyFamily K (Y ⊗ₖ ray north) = (1:ℝ) • (ray north ⊗ₖ V)) :
    ∑ r, score s (read G X (K r)) (read H Y (K r)) ≤
      (1-θ)*(G*V).trace.re + (H*V).trace.re := by
  have z := read_sum y H
  rw [one_mul] at z
  rw [← read_sum x G,← z,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa using score_le p q (read_pos g hx (K i)) (read_pos h hy (K i)) 0

omit [DecidableEq I] in
theorem success {K : R → Matrix (Bool × O) (I × Bool) ℂ}
    (hy : Y.PosSemidef) (h : H.PosSemidef)
    (x : applyFamily K (X ⊗ₖ ray north) = θ • (ray north ⊗ₖ A))
    (y : applyFamily K (Y ⊗ₖ ray north) = (0:ℝ) • (ray north ⊗ₖ A)) (G : Matrix O O ℂ) :
    ∑ r, score s (read G X (K r)) (read H Y (K r)) =
      if s = 0 then θ*(G*A).trace.re else 0 := by
  by_cases z : s = 0
  · simp only [score,z,ite_true,read_sum x G]
  have b := read_sum y H
  rw [zero_mul] at b
  have a (r : R) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => read_pos h hy (K i))).mp b r (Finset.mem_univ _)
  simp [score,z,a,Real.zero_rpow z]

end FlagPowers
