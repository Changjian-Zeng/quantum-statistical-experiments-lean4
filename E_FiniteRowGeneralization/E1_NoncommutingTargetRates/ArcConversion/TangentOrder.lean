import OrderScalar

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L I : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {D : Packet L → ℝ} {b : L} {X Y : L → Sq I}

theorem Tangent.anchor_gain (r : Tangent b D) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ t : ℝ, 0 < t →
      D (scalarInput (fun i => log (anchorFactor b t i))) = t * log t * q := by
  obtain ⟨c,p,h,w⟩ := r.scalar
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ => p i,fun t ht => ?_⟩
  rw [w]
  simp only [anchorFactor,ite_true,exp_log ht]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = b
  · simp [e,h]
  simp [e]

omit [Fintype L] in
theorem Tangent.anchor (r : Tangent b D)
    (hx : ∀ i, (X i).PosDef) {t : ℝ} (ht : 0 < t) :
    D (packetOf (fun i => anchorFactor b t i • X i)
      (fun i => (hx i).smul (anchorFactor_pos b ht i))) =
      t * D (packetOf X hx) + (X b).trace.re * D (scalarInput
        (fun i => log (anchorFactor b t i))) := by
  have h := r.scale hx (fun i => log (anchorFactor b t i))
  have e : packetOf (fun i => exp (log (anchorFactor b t i)) • X i)
      (fun i => (hx i).smul (exp_pos _)) =
      packetOf (fun i => anchorFactor b t i • X i)
        (fun i => (hx i).smul (anchorFactor_pos b ht i)) := by
    unfold packetOf
    congr 1
    simp only [exp_log (anchorFactor_pos b ht _)]
  rw [e,exp_log (anchorFactor_pos b ht _),show anchorFactor b t b = t by simp [anchorFactor]] at h
  exact h

theorem Tangent.strict_background (r : Tangent b D)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (e : X b = Y b) (p : ∀ i, i ≠ b → (Y i - X i).PosDef) :
    D (packetOf Y hy) ≤ D (packetOf X hx) := by
  let Z := fun i => if i = b then X b else Y i - X i
  have hz : ∀ i, (Z i).PosDef := by
    intro i
    unfold Z
    split
    · exact hx b
    next h => exact p i h
  obtain ⟨q,hq,k⟩ := r.anchor_gain
  have a : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have l := ((tendsto_const_nhds (x := (1:ℝ))).add a).mul_const (D (packetOf Y hy))
  have v := (tendsto_const_nhds (x := D (packetOf X hx))).add (a.mul_const (D (packetOf Z hz)))
  rw [add_zero,one_mul] at l
  rw [zero_mul,add_zero] at v
  apply le_of_tendsto_of_tendsto l v
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with t ht hs
  change 0 < t at ht
  change t < 1 at hs
  have hp := add_pos one_pos ht
  have u := fold_step hx (fun i => (hz i).smul (anchorFactor_pos b ht i))
    (fun i => (hy i).smul (anchorFactor_pos b hp i)) (fun i => by
      by_cases hi : i = b
      · subst i
        simp [Z,anchorFactor,e,add_smul]
      simp [Z,anchorFactor,hi])
  have g := r.mono _ _ u
  rw [r.add,r.anchor hy hp,r.anchor hz ht,k _ ht,k _ hp] at g
  have nz := (Complex.nonneg_iff.mp (hz b).posSemidef.trace_nonneg).1
  have ny := (Complex.nonneg_iff.mp (hy b).posSemidef.trace_nonneg).1
  have na : 0 ≤ (Y b).trace.re * ((1+t) * log (1+t) * q) :=
    mul_nonneg ny (mul_nonneg (mul_nonneg hp.le (log_nonneg (by linarith))) hq)
  have nb : (Z b).trace.re * (t * log t * q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos nz (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.le (log_neg ht hs).le) hq)
  linarith

theorem Tangent.background (r : Tangent b D)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (e : X b = Y b) (p : ∀ i, i ≠ b → X i ≤ Y i) :
    D (packetOf Y hy) ≤ D (packetOf X hx) := by
  obtain ⟨q,hq,k⟩ := r.anchor_gain
  have a : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds)))
  have u := a.mul_const (D (packetOf Y hy))
  have v := (a.mul_const (D (packetOf X hx))).add
    (((a.mul (a.log one_ne_zero)).mul_const q).const_mul (X b).trace.re)
  rw [one_mul] at u
  rw [log_one,one_mul,one_mul,zero_mul,mul_zero,add_zero] at v
  apply le_of_tendsto_of_tendsto u v
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := add_pos one_pos ht
  rw [← r.uniform hy hp,← k _ hp,← r.anchor hx hp]
  apply r.strict_background
  · simp [anchorFactor,e]
  intro i hi
  simp only [anchorFactor,ite_eq_right hi,one_smul]
  exact thick_difference (hy i) (p i hi) ht

end OrderFamily
