import CompleteStep

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000

variable {F : Type} [Fintype F] [DecidableEq F]
    {R : Sq F} {V : Sq F →ₗ[ℂ] Sq F} {Z : ℕ → Sq F}

theorem psd_trace_vanish (hp : ∀ n, (Z n).PosSemidef)
    (ht : Tendsto (fun n => (Z n).trace.re) atTop (𝓝 0)) :
    Tendsto Z atTop (𝓝 0) := by
  have lim : Tendsto (fun n => ((Z n).trace.re : ℂ) • (1 : Sq F)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto _ |>.comp ht).smul
      (tendsto_const_nhds (x := (1 : Sq F)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp lim)
  intro n
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    ((loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one (hp n))) (hp n).nonneg

omit [Fintype F] [DecidableEq F] in
theorem orbit_step (h0 : Z 0 = 0) (hs : ∀ n, Z (n+1) = R + V (Z n)) (n : ℕ) :
    Z (n+1) = Z n + (V ^ n) R := by
  induction n with
  | zero => rw [hs, h0, map_zero, pow_zero, one_apply_eq_self, add_zero, zero_add]
  | succ n ih =>
    rw [hs (n+1), ih, map_add, ← add_assoc, ← hs n, pow_succ', mul_apply_eq_comp, ih]

omit [Fintype F] [DecidableEq F] in
theorem orbit_pos (hr : R.PosSemidef) (hv : ∀ M : Sq F, M.PosSemidef → (V M).PosSemidef)
    (n : ℕ) : ((V ^ n) R).PosSemidef := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]; exact hr
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hv _ ih

omit [DecidableEq F] in
theorem orbit_trace_vanish (hr : R.PosSemidef) (hv : ∀ M : Sq F, M.PosSemidef → (V M).PosSemidef)
    (ht : ∀ M : Sq F, M.PosSemidef → (V M).trace.re ≤ M.trace.re)
    (h0 : Z 0 = 0) (hs : ∀ n, Z (n+1) = R + V (Z n))
    (hlim : Tendsto (fun n => (Z n).trace.re / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((V ^ n) R).trace.re) atTop (𝓝 0) := by
  have hp := orbit_pos hr hv
  have bound (n : ℕ) : (n : ℝ) * ((V ^ n) R).trace.re ≤ (Z n).trace.re := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [orbit_step h0 hs n, Matrix.trace_add, Complex.add_re, Nat.cast_succ]
      apply le_trans (mul_le_mul_of_nonneg_left (show ((V ^ (n+1)) R).trace.re ≤
        ((V ^ n) R).trace.re by rw [pow_succ', mul_apply_eq_comp]; exact ht _ (hp n))
        (by positivity : 0 ≤ (n : ℝ)+1))
      rw [add_mul, one_mul]
      exact add_le_add_left ih _
  apply squeeze_zero (fun n => (Complex.nonneg_iff.mp (hp n).trace_nonneg).1) _
    ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  intro n
  apply (le_div_iff₀' (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mpr
  rw [orbit_step h0 hs n, Matrix.trace_add, Complex.add_re, Nat.cast_succ, add_mul, one_mul]
  exact add_le_add_left (bound n) _

/-- Restrict to matrices whose iterates vanish. This removes the invariant part
without requiring strict contraction on the whole matrix space. -/
def vanishing (V : Sq F →ₗ[ℂ] Sq F) : Submodule ℂ (Sq F) where
  carrier := {M | Tendsto (fun n : ℕ => (V ^ n) M) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simpa only [map_add, add_zero] using hx.add hy
  smul_mem' := by
    intro c X hx
    simp only [Set.mem_ofPred_eq] at *
    simpa only [map_smul, smul_zero] using hx.const_smul c

theorem vanishing_apply {A : Sq F} (h : A ∈ vanishing V) : V A ∈ vanishing V := by
  change Tendsto (fun n : ℕ => (V ^ n) A) atTop (𝓝 0) at h
  change Tendsto (fun n : ℕ => (V ^ n) (V A)) atTop (𝓝 0)
  simpa only [pow_succ, mul_apply_eq_comp] using (tendsto_add_atTop_iff_nat 1).mpr h

theorem orbit_limit (h0 : Z 0 = 0) (hs : ∀ n, Z (n+1) = R + V (Z n))
    (hr : Tendsto (fun n : ℕ => (V ^ n) R) atTop (𝓝 0)) :
    ∃ W : Sq F, Tendsto Z atTop (𝓝 W) ∧ W = R + V W := by
  have hz (n : ℕ) : Z n ∈ vanishing V := by
    induction n with
    | zero => rw [h0]; exact (vanishing V).zero_mem
    | succ n ih => rw [hs]; exact (vanishing V).add_mem hr (vanishing_apply ih)
  let S := (vanishing V).map (LinearMap.id - V)
  have mem (n : ℕ) : R - (V ^ n) R ∈ S := by
    refine ⟨Z n, hz n, ?_⟩
    change Z n - V (Z n) = R - (V ^ n) R
    have e := (orbit_step h0 hs n).symm.trans (hs n)
    exact (sub_eq_sub_iff_add_eq_add).mpr (by rw [e])
  have lim : Tendsto (fun n : ℕ => R - (V ^ n) R) atTop (𝓝 R) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := R)).sub hr
  have hR : R ∈ S := S.isClosed_of_finiteDimensional.mem_of_tendsto lim (Eventually.of_forall mem)
  obtain ⟨W,hw,he⟩ := hR
  change W - V W = R at he
  change Tendsto (fun n : ℕ => (V ^ n) W) atTop (𝓝 0) at hw
  have fix := sub_eq_iff_eq_add.mp he
  refine ⟨W,?_,fix⟩
  have eq (n : ℕ) : Z n = W - (V ^ n) W := by
    induction n with
    | zero => rw [h0, pow_zero, one_apply_eq_self, sub_self]
    | succ n ih =>
      rw [hs, ih, map_sub, ← add_sub_assoc, ← fix, pow_succ', mul_apply_eq_comp]
  simpa only [← eq, sub_zero] using (tendsto_const_nhds (x := W)).sub hw

theorem positive_fixed (hr : R.PosSemidef) (hv : ∀ M : Sq F, M.PosSemidef → (V M).PosSemidef)
    (ht : ∀ M : Sq F, M.PosSemidef → (V M).trace.re ≤ M.trace.re)
    (h0 : Z 0 = 0) (hs : ∀ n, Z (n+1) = R + V (Z n))
    (hlim : Tendsto (fun n => (Z n).trace.re / (n : ℝ)) atTop (𝓝 0)) :
    ∃ W : Sq F, W.PosSemidef ∧ W = R + V W := by
  have hz (n : ℕ) : (Z n).PosSemidef := by
    induction n with
    | zero => rw [h0]; exact Matrix.PosSemidef.zero
    | succ n ih => rw [hs]; exact hr.add (hv _ ih)
  have v := psd_trace_vanish (orbit_pos hr hv) (orbit_trace_vanish hr hv ht h0 hs hlim)
  obtain ⟨W,lim,fix⟩ := orbit_limit h0 hs v
  exact ⟨W, Matrix.nonneg_iff_posSemidef.mp
    (ge_of_tendsto lim (Eventually.of_forall fun n => (hz n).nonneg)), fix⟩

end JointLift
#print axioms JointLift.psd_trace_vanish
#print axioms JointLift.orbit_step
#print axioms JointLift.orbit_pos
#print axioms JointLift.orbit_trace_vanish
#print axioms JointLift.vanishing
#print axioms JointLift.vanishing_apply
#print axioms JointLift.orbit_limit
#print axioms JointLift.positive_fixed
