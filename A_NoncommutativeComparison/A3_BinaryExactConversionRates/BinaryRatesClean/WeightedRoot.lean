import ArcLinks

noncomputable section
namespace ArcOrder
open Matrix JointGrid RegularBridge WindowBridge QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    {M : Sq D} {N : Sq O}

theorem root_mass (a : M.PosDef) : CFC.sqrt M = massPower M (1/2) := by
  obtain ⟨A,v,p,hv,e⟩ := mass_spectrum a
  let f := fun i => v i ^ (1/2 : ℝ)
  have ap (i : D) := (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg
  have pf := eval_definite (x := f) ap p.total (fun i => rpow_pos_of_pos (hv i) _)
  have eq : (binEval A f)^2 = M := by
    rw [sq,spectral_mul p,← e]
    congr 1
    funext i
    unfold f
    rw [← rpow_add (hv i), show (1:ℝ)/2 + 1/2 = 1 by norm_num, rpow_one]
  rw [← e,mass_power p hv,e,← eq,CFC.sqrt_sq _ pf.posSemidef.nonneg]

theorem sqrt_weighted (a : M.PosDef) (b : N.PosDef) {R : Matrix D O ℂ} {z : ℝ}
    (h : M * R = Real.exp z • (R * N)) :
    CFC.sqrt M * R = Real.exp (z/2) • (R * CFC.sqrt N) := by
  have e : R * (exp z • N) = M * R := by rw [Matrix.mul_smul, h]
  have t := mass_intertwine (b.smul (exp_pos z)).posSemidef a.posSemidef e (1/2)
  rw [← root_mass a, ← root_mass (b.smul (exp_pos z))] at t
  have ps : 0 ≤ exp (z/2) • CFC.sqrt N :=
    smul_nonneg (exp_pos _).le (CFC.sqrt_nonneg N)
  have eq : (exp (z/2) • CFC.sqrt N)^2 = exp z • N := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← exp_add,
      add_halves, CFC.sqrt_mul_sqrt_self _ b.posSemidef.nonneg]
  rw [← t, ← eq, CFC.sqrt_sq _ ps, Matrix.mul_smul]

end ArcOrder
#print axioms ArcOrder.root_mass
#print axioms ArcOrder.sqrt_weighted
