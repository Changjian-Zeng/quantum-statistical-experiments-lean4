import PulseBranch

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker Topology
variable {d b f n m : ℕ}
variable (Φ : CPTPMap (Word d n × Fin b) (Word f m × Fin b))
  (X : Space d) (Y : Space f) (A : Space b) (P : LineData d) (Q : LineData f) (U : LineData b)
  (R : Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ)
  (T : Matrix (Word f m × Fin b) (Word f m × Fin b) ℂ)

def crossBranch (z : ℂ) (j : Fin Φ.krausLen) :=
  phaseField T z * jointState m (pulseBackward Y Q z) (pulseBackward A U z) * Φ.kraus j *
    (jointState n (pulseForward X P z) (pulseForward A U z) * phaseField R (1-z))

set_option maxHeartbeats 950000 in
theorem cross_branch_entries (hT : IsFaithfulState T) (hr : ∀ t : ℝ, Φ.apply (jointState n (rimState X P t) (rimState A U t)) ≤
      jointState m (rimState Y Q t) (rimState A U t)) :
    ∀ᵐ u : ℝ, ∃ V, branchEnergy Φ V ≤ 1 ∧
      ∀ j, PulseEntries u (fun z => crossBranch Φ X Y A P Q U R T z j) (V j) := by
  filter_upwards [pulse_entries X P,pulse_entries A U,pulse_entries Y Q] with u h k l
  obtain ⟨M,_,fwd,_,_,sq⟩ := h
  obtain ⟨M₁,N,_,g,inv,sq₁⟩ := l
  obtain ⟨K,L,a,c,inv',sq'⟩ := k
  have p := PulseEntries.phase T u (f := fun z => z) (fun _ => analyticAt_id)
    (by intro z hz h'; exact ⟨by linarith,h'.le⟩)
  have q := PulseEntries.phase R u (f := fun z => 1-z)
    (fun _ => analyticAt_const.sub analyticAt_id)
    (by intro z hz h'; rw [Complex.sub_re,Complex.one_re]; constructor <;> linarith)
  refine ⟨fun j => phaseField T (1+Complex.I*u) * jointState m N L * Φ.kraus j *
    (jointState n M K * phaseField R (1-(1+Complex.I*u))),?_,
    fun j => ((p.mul (g.joint m c)).mul (PulseEntries.const u (Φ.kraus j))).mul
      ((fwd.joint n a).mul q)⟩
  apply rim_right Φ hT (phase_edge_square hT u) (pulse_joint_cancel m inv inv')
  have hU : phaseField R (1-(1+Complex.I*u)) * (phaseField R (1-(1+Complex.I*u)))ᴴ = 1 := by
    rw [show (1:ℂ)-(1+Complex.I*u) = -(Complex.I*u) by ring,phase_reflect,phase_cancel]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (jointState n M K),hU,
    Matrix.mul_one,pulse_joint_square,pulse_joint_square,sq,sq₁,sq']
  exact hr u

theorem cross_branch_axis (t : ℝ) :
    crossBranch Φ X Y A P Q U R T (Complex.I*t) =
      fun j => (jointState m (pulseForward Y Q (Complex.I*t)) (pulseForward A U (Complex.I*t)) *
        phaseField T (-(Complex.I*t)))ᴴ * Φ.kraus j *
        (jointState n (pulseForward X P (Complex.I*t)) (pulseForward A U (Complex.I*t)) *
        phaseField R (1-Complex.I*t)) := by
  funext j
  rw [crossBranch,pulse_axial_adjoint,pulse_axial_adjoint,conjTranspose_mul,phase_reflect,
    pulse_joint_adj]

theorem cross_branch_left (hR : IsFaithfulState R) (t : ℝ) :
    branchEnergy Φ (crossBranch Φ X Y A P Q U R T (Complex.I*t)) = 1 := by
  let W (k : ℕ) := jointState k (pulseForward X P (Complex.I*t)) (pulseForward A U (Complex.I*t))
  have hw (k : ℕ) : (W k)ᴴ * W k = 1 := by
    unfold W
    rw [pulse_joint_adj]
    exact pulse_joint_cancel k (mem_unitaryGroup_iff'.mp (pulse_axial X P t))
      (mem_unitaryGroup_iff'.mp (pulse_axial A U t))
  let D := jointState m (pulseForward Y Q (Complex.I*t)) (pulseForward A U (Complex.I*t))
  have hd : Dᴴ * D = 1 := by
    unfold D
    rw [pulse_joint_adj]
    exact pulse_joint_cancel m (mem_unitaryGroup_iff'.mp (pulse_axial Y Q t))
      (mem_unitaryGroup_iff'.mp (pulse_axial A U t))
  have ho : D * phaseField T (-(Complex.I*t)) * (D * phaseField T (-(Complex.I*t)))ᴴ = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D,phase_reflect,
      phase_cancel,Matrix.mul_one,mul_eq_one_comm.mp hd]
  rw [cross_branch_axis,rim_energy,trace_mul_comm,← Matrix.mul_assoc,conjTranspose_conjTranspose,
    ho,Matrix.one_mul,Φ.apply_trace]
  change ((W n * phaseField R (1-Complex.I*t) * (W n * phaseField R (1-Complex.I*t))ᴴ).trace).re = _
  rw [show (1:ℂ)-Complex.I*t = 1+Complex.I*(-t:ℝ) by push_cast; ring,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (W n),phase_edge_square hR,
    trace_mul_cycle,hw,Matrix.one_mul,hR.2,Complex.one_re]

theorem cross_branch_real {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) :
    crossBranch Φ X Y A P Q U R T x =
      branchVector Φ R T
        (fun t : ℝ => jointState m (pulseForward Y Q t) (pulseForward A U t))
        (fun t : ℝ => jointState n (pulseForward X P t) (pulseForward A U t)) x := by
  have h : |(x:ℂ).re| < 1 := by rw [Complex.ofReal_re,abs_of_pos hx]; linarith
  have inv := Matrix.inv_eq_left_inv
    (pulse_joint_cancel m (pulse_cancel Y Q h) (pulse_cancel A U h))
  funext j
  rw [crossBranch,branchVector,stripBranch,inv,phase_real,
    show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; rfl,phase_real]
  rfl
end LieMemory
