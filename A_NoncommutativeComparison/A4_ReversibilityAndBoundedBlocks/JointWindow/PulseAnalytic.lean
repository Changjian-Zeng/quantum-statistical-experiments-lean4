import PulseBounds
import PulseRim
import RimEnergy

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d b n m e : ℕ}

theorem phase_cancel (R : Matrix ι ι ℂ) (z : ℂ) :
    phaseField R (-z) * phaseField R z = 1 := by
  rw [← phase_add,neg_add_cancel,phase_zero]

theorem phase_reflect (R : Matrix ι ι ℂ) (t : ℝ) :
    (phaseField R (-(Complex.I*t)))ᴴ = phaseField R (Complex.I*t) := by
  rw [← phase_adj,conjTranspose_conjTranspose]

theorem phase_edge_square {T : Matrix ι ι ℂ} (hT : IsFaithfulState T) (u : ℝ) :
    phaseField T (1+Complex.I*u) * (phaseField T (1+Complex.I*u))ᴴ = T := by
  rw [phase_add,phase_one hT,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (CFC.sqrt T),phase_adj,
    ← phase_add,add_neg_cancel,phase_zero,
    Matrix.mul_one,root_product hT]

def pulseForward (X : Space d) (P : LineData d) (z : ℂ) :=
  phaseField X z * stripMatrix P.forward z

def pulseBackward (X : Space d) (P : LineData d) (z : ℂ) :=
  stripMatrix P.backward z * phaseField X (-z)

theorem pulse_cancel (X : Space d) (P : LineData d) {z : ℂ} (hz : |z.re| < 1) :
    pulseBackward X P z * pulseForward X P z = 1 := by
  rw [pulseBackward,pulseForward,Matrix.mul_assoc,← Matrix.mul_assoc (phaseField X (-z)),
    phase_cancel,Matrix.one_mul,(P.pair.unit _ hz).2]

theorem pulse_axial (X : Space d) (P : LineData d) (t : ℝ) :
    pulseForward X P (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ :=
  (unitaryGroup (Fin d) ℂ).mul_mem (phase_unitary X t) (P.pair.axial t)

theorem pulse_axial_adjoint (X : Space d) (P : LineData d) (t : ℝ) :
    pulseBackward X P (Complex.I*t) = (pulseForward X P (Complex.I*t))ᴴ := by
  exact left_inv_eq_right_inv (pulse_cancel X P (z := Complex.I*t) (by simp))
    (mem_unitaryGroup_iff.mp (pulse_axial X P t))

theorem pulse_entries (X : Space d) (P : LineData d) :
    ∀ᵐ u : ℝ, ∃ M N : Space d,
      PulseEntries u (pulseForward X P) M ∧ PulseEntries u (pulseBackward X P) N ∧
      N * M = 1 ∧ M * Mᴴ = rimState X P u := by
  filter_upwards [P.pair.edge_values] with u h
  obtain ⟨V,W,hv,hw,_,inv,eq⟩ := h.1
  obtain ⟨v,w⟩ := PulseEntries.strip (S := P) hv hw
  have a := PulseEntries.phase X u (f := fun z => z) (fun _ => analyticAt_id)
    (by intro z hz h'; exact ⟨by linarith,h'.le⟩)
  have c := PulseEntries.phase X u (f := fun z => -z) (fun _ => analyticAt_id.neg)
    (by intro z hz h'; rw [Complex.neg_re]; constructor <;> linarith)
  refine ⟨_,_,a.mul v,w.mul c,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (phaseField X (-_)),phase_cancel,Matrix.one_mul,inv]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ V,eq,rimState]

theorem pulse_joint_cancel (n : ℕ) {F G : Space d} {K L : Space b} (h : G * F = 1) (k : L * K = 1) :
    jointState n G L * jointState n F K = 1 := by
  rw [jointState,jointState,← mul_kronecker_mul,tensorPowerMat_mul,h,k,
    tensorPowerMat_one,one_kronecker_one]

theorem pulse_joint_adj (n : ℕ) (F : Space d) (K : Space b) :
    (jointState n F K)ᴴ = jointState n Fᴴ Kᴴ := by
  rw [jointState,conjTranspose_kronecker,tensorPowerMat_conjTranspose]; rfl

theorem pulse_joint_square (n : ℕ) (F : Space d) (K : Space b) :
    jointState n F K * (jointState n F K)ᴴ = jointState n (F * Fᴴ) (K * Kᴴ) := by
  rw [pulse_joint_adj,jointState,jointState,← mul_kronecker_mul,tensorPowerMat_mul]; rfl

variable (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
  (X : Space d) (A : Space b) (P : LineData d) (Q : LineData b)
  (R : Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ)
  (T : Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ)

def pulseBranch (z : ℂ) (j : Fin Φ.krausLen) :=
  phaseField T z * jointState m (pulseBackward X P z) (pulseBackward A Q z) * Φ.kraus j *
    (jointState n (pulseForward X P z) (pulseForward A Q z) * phaseField R (1-z))

set_option maxHeartbeats 950000 in
theorem pulse_branch_entries (hT : IsFaithfulState T) (hr : rimOrder Φ X A P Q) :
    ∀ᵐ u : ℝ, ∃ V, branchEnergy Φ V ≤ 1 ∧
      ∀ j, PulseEntries u (fun z => pulseBranch Φ X A P Q R T z j) (V j) := by
  filter_upwards [pulse_entries X P,pulse_entries A Q] with u h k
  obtain ⟨M,N,f,g,inv,sq⟩ := h
  obtain ⟨K,L,a,c,inv',sq'⟩ := k
  have p := PulseEntries.phase T u (f := fun z => z) (fun _ => analyticAt_id)
    (by intro z hz h'; exact ⟨by linarith,h'.le⟩)
  have q := PulseEntries.phase R u (f := fun z => 1-z)
    (fun _ => analyticAt_const.sub analyticAt_id)
    (by intro z hz h'; rw [Complex.sub_re,Complex.one_re]; constructor <;> linarith)
  refine ⟨fun j => phaseField T (1+Complex.I*u) * jointState m N L * Φ.kraus j *
    (jointState n M K * phaseField R (1-(1+Complex.I*u))),?_,
    fun j => ((p.mul (g.joint m c)).mul (PulseEntries.const u (Φ.kraus j))).mul
      ((f.joint n a).mul q)⟩
  apply rim_right Φ hT (phase_edge_square hT u) (pulse_joint_cancel m inv inv')
  have hU : phaseField R (1-(1+Complex.I*u)) * (phaseField R (1-(1+Complex.I*u)))ᴴ = 1 := by
    rw [show (1:ℂ)-(1+Complex.I*u) = -(Complex.I*u) by ring,phase_reflect,phase_cancel]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (jointState n M K),hU,
    Matrix.mul_one,pulse_joint_square,pulse_joint_square,sq,sq']
  exact hr u

theorem pulse_branch_axis (t : ℝ) :
    pulseBranch Φ X A P Q R T (Complex.I*t) =
      fun j => (jointState m (pulseForward X P (Complex.I*t)) (pulseForward A Q (Complex.I*t)) *
        phaseField T (-(Complex.I*t)))ᴴ * Φ.kraus j *
        (jointState n (pulseForward X P (Complex.I*t)) (pulseForward A Q (Complex.I*t)) *
        phaseField R (1-Complex.I*t)) := by
  funext j
  rw [pulseBranch,pulse_axial_adjoint,pulse_axial_adjoint,conjTranspose_mul,phase_reflect,
    pulse_joint_adj]

theorem pulse_branch_left (hR : IsFaithfulState R) (t : ℝ) :
    branchEnergy Φ (pulseBranch Φ X A P Q R T (Complex.I*t)) = 1 := by
  let W (k : ℕ) := jointState k (pulseForward X P (Complex.I*t)) (pulseForward A Q (Complex.I*t))
  have hw (k : ℕ) : (W k)ᴴ * W k = 1 := by
    unfold W
    rw [pulse_joint_adj]
    exact pulse_joint_cancel k (mem_unitaryGroup_iff'.mp (pulse_axial X P t))
      (mem_unitaryGroup_iff'.mp (pulse_axial A Q t))
  have ho : W m * phaseField T (-(Complex.I*t)) * (W m * phaseField T (-(Complex.I*t)))ᴴ = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (W m),phase_reflect,
      phase_cancel,Matrix.mul_one,mul_eq_one_comm.mp (hw m)]
  rw [pulse_branch_axis,rim_energy,trace_mul_comm,← Matrix.mul_assoc,conjTranspose_conjTranspose,
    ho,Matrix.one_mul,Φ.apply_trace]
  change ((W n * phaseField R (1-Complex.I*t) * (W n * phaseField R (1-Complex.I*t))ᴴ).trace).re = _
  rw [show (1:ℂ)-Complex.I*t = 1+Complex.I*(-t:ℝ) by push_cast; ring,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (W n),phase_edge_square hR,
    trace_mul_cycle,hw,Matrix.one_mul,hR.2,Complex.one_re]

theorem pulse_branch_real {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) :
    pulseBranch Φ X A P Q R T x =
      branchVector Φ R T
        (fun t : ℝ => jointState m (pulseForward X P t) (pulseForward A Q t))
        (fun t : ℝ => jointState n (pulseForward X P t) (pulseForward A Q t)) x := by
  have h : |(x:ℂ).re| < 1 := by rw [Complex.ofReal_re,abs_of_pos hx]; linarith
  have inv := Matrix.inv_eq_left_inv
    (pulse_joint_cancel m (pulse_cancel X P h) (pulse_cancel A Q h))
  funext j
  rw [pulseBranch,branchVector,stripBranch,inv,phase_real,
    show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; rfl,phase_real]
  rfl
end LieMemory
