import JointBranch
import CompleteReturn

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker Topology
variable {d b f n m h k : ℕ}

theorem cross_stationary {X : Fin h → Space d} {Y : Fin h → Space f} {aux : Bool}
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (input : Cross aux X Y n m k)
    {ρ : Matrix (Word d n) (Word d n) ℂ} (hρ : IsFaithfulState ρ) :
    stationaryComparison k (copies X n) (copies Y m) ρ := by
  have hp (i : Fin h) : IsFaithfulState (copies X n i) := tensorPowerMat_isFaithfulState (hx i) n
  have hq (i : Fin h) : IsFaithfulState (copies Y m i) := tensorPowerMat_isFaithfulState (hy i) m
  refine stationary_comparison (fun i => (hp i).1) (fun i => (hq i).1) ?_ hρ
  rcases input.2 with pure | ⟨_,b,A,ha,exactRows⟩
  · exact unaided_comparison pure
  rcases ha.2 with hc | ⟨hh,hne⟩
  · exact shared_comparison (fun i => (hp i).1) (fun i => (hq i).1)
      ⟨b,A,fun i => (ha.1 i).1,hc,exactRows⟩
  subst h
  exact pair_comparison hp hq ha.1 (hne 0 1 (by decide)) exactRows

def lineShift (X : Space d) (P : LineData d) :=
  anchor X + (2:ℂ) • deriv (stripMatrix P.forward) 0

theorem lineShift_hermitian (X : Space d) (P : LineData d) : (lineShift X P).IsHermitian := by
  have h : (anchor X).IsHermitian := cfc_predicate Real.log _
  exact h.add (line_hermitian (fun _ : Unit => P) ())

def lineReal (n : ℕ) (X : Space d) (A : Space b) (P : LineData d) (U : LineData b) :=
  realProduct n (anchorField (anchor X) (fun _ : Unit => P))
    (anchorField (anchor A) (fun _ : Unit => U)) ()

theorem lineReal_differentiable (n : ℕ) (X : Space d) (A : Space b) (P : LineData d) (U : LineData b) :
    lineReal n X A P U 0 = 1 ∧ DifferentiableAt ℝ (lineReal n X A P U) 0 := by
  have h := real_product_at n (anchor_normalized (anchor X) (fun _ : Unit => P))
    (anchor_normalized (anchor A) (fun _ : Unit => U)) ()
  exact ⟨h.1,h.2.differentiableAt⟩

theorem lineReal_velocity (n : ℕ) (X : Space d) (A : Space b) (P : LineData d) (U : LineData b) :
    twiceAtZero (lineReal n X A P U) = jointGenerator n (lineShift X P) (lineShift A U) := by
  have he := congrFun (real_velocity n (anchor_normalized (anchor X) (fun _ : Unit => P))
    (anchor_normalized (anchor A) (fun _ : Unit => U))) ()
  rw [alongGenerator,anchor_double,anchor_double] at he
  exact he

theorem joint_generator_deficit
    (Φ : CPTPMap (Word d n × Fin b) (Word f m × Fin b))
    {ρ : Space d} {σ : Space f} {ω : Space b}
    (hρ : IsFaithfulState ρ) (hσ : IsFaithfulState σ) (hω : IsFaithfulState ω)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n ρ ω)) = ω)
    {L : Space d} {M : Space f} (K : Space b) {a c : ℝ}
    (ha : cfc Real.log ρ = L + a • (1 : Space d))
    (hc : cfc Real.log σ = M + c • (1 : Space f)) :
    evaluation (Φ.apply (jointState n ρ ω))
      (cfc Real.log (jointState m σ ω) - jointGenerator m M K) +
    evaluation (jointState n ρ ω) (jointGenerator n L K - cfc Real.log (jointState n ρ ω)) =
    (m:ℝ)*c - (n:ℝ)*a := by
  have t : (jointState n ρ ω).trace = 1 := joint_trace hρ.2 hω.2 n
  have s := (Φ.apply_trace _).trans t
  have aux : auxiliaryMarginal (jointState n ρ ω) = ω :=
    marginal_tensor _ _ (tensor_trace_one hρ.2 n)
  simp only [joint_log n hρ.1 hω.1,joint_log m hσ.1 hω.1,ha,hc,
    subtract_evaluation,split_evaluation,fixed,aux,map_add,system_scalar s,system_scalar t]
  ring

variable (Φ : CPTPMap (Word d n × Fin b) (Word f m × Fin b))
  (X : Space d) (Y : Space f) (A : Space b) (P : LineData d) (Q : LineData f) (U : LineData b)

theorem cross_contract
    {R : Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ}
    {T : Matrix (Word f m × Fin b) (Word f m × Fin b) ℂ}
    (hR : IsFaithfulState R) (hT : IsFaithfulState T)
    (hr : ∀ t : ℝ, Φ.apply (jointState n (rimState X P t) (rimState A U t)) ≤
      jointState m (rimState Y Q t) (rimState A U t)) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), branchEnergy Φ (branchVector Φ R T
      (lineReal m Y A Q U) (lineReal n X A P U) x) ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx h
  have hx' : 2*x ≤ 1 := by linarith
  have he := pulse_energy (G := crossBranch Φ X Y A P Q U R T)
    (cross_branch_left Φ X Y A P Q U R T hR)
    (cross_branch_entries Φ X Y A P Q U R T hT hr) hx hx'
  rw [cross_branch_real _ _ _ _ _ _ _ _ _ hx hx'] at he
  exact he

theorem joint_offset [NeZero d] [NeZero f] {ω : Space b} (hω : IsFaithfulState ω)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n (gibbs (lineShift X P)) ω)) = ω)
    (hr : ∀ t : ℝ, Φ.apply (jointState n (rimState X P t) (rimState A U t)) ≤
      jointState m (rimState Y Q t) (rimState A U t)) :
    (m:ℝ) * logOffset (lineShift Y Q) ≤ (n:ℝ) * logOffset (lineShift X P) := by
  have hx := lineShift_hermitian X P
  have hy := lineShift_hermitian Y Q
  have hρ := gibbs_faithful hx
  have hσ := gibbs_faithful hy
  have hR : IsFaithfulState (jointState n (gibbs (lineShift X P)) ω) := tensor_reference hρ hω
  have hT : IsFaithfulState (jointState m (gibbs (lineShift Y Q)) ω) := tensor_reference hσ hω
  obtain ⟨hx₀,dx⟩ := lineReal_differentiable n X A P U
  obtain ⟨hy₀,dy⟩ := lineReal_differentiable m Y A Q U
  have hh := (trace_slope hR hy₀ hx₀ dy dx (cross_contract Φ X Y A P Q U hR hT hr)).2
  rw [lineReal_velocity,lineReal_velocity,
    joint_generator_deficit Φ hρ hσ hω fixed (lineShift A U) (gibbs_log hx) (gibbs_log hy)] at hh
  exact sub_nonpos.mp hh
end LieMemory
