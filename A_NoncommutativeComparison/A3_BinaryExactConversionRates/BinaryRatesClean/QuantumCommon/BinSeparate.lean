import CircleRigidity

noncomputable section
open Matrix Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace QuantumCommon
variable {G H W : Type} [Fintype G] [Fintype H] [Fintype W]
  [DecidableEq G] [DecidableEq H] [DecidableEq W]

set_option maxHeartbeats 1000000
variable {A : Matrix H H ℂ} {B : Matrix G G ℂ} {J : Matrix H W ℂ} {V : Matrix G W ℂ}

/-- The joint upper set retains one and the same interpolating map. -/
def binUpper (A : Matrix H H ℂ) (J : Matrix H W ℂ) (V : Matrix G W ℂ) :
    Set (Matrix G G ℂ × Matrix G G ℂ) :=
  {x | ∃ K : Matrix G H ℂ, K * J = V ∧ K * Kᴴ ≤ x.1 ∧ K * A * Kᴴ ≤ x.2}

theorem binUpper_bound {K : Matrix G H ℂ} {X : Matrix G G ℂ}
    (hle : K * Kᴴ ≤ X) : ‖K‖ ≤ ‖X‖ + 1 := by
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (posSemidef_self_mul_conjTranspose K).nonneg
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self Kᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h₁
  rw [h₁] at h
  nlinarith only [h, sq_nonneg (‖K‖ - 1/2)]

omit [Fintype W] [DecidableEq W] in
theorem binUpper_closed (A : Matrix H H ℂ) (J : Matrix H W ℂ) (V : Matrix G W ℂ) :
    IsClosed (binUpper A J V) := by
  apply IsSeqClosed.isClosed
  intro x l hx hl
  choose K hK h₁ h₂ using hx
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (((continuous_fst.tendsto l).comp hl).norm.eventually (gt_mem_nhds (lt_add_one ‖l.1‖)))
  have hk (n : ℕ) : K (n+m) ∈ Metric.closedBall (0 : Matrix G H ℂ) (‖l.1‖ + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu : ‖(x (n+m)).1‖ < ‖l.1‖ + 1 := hm (n+m) (by omega)
    exact (binUpper_bound (h₁ (n+m))).trans (by linarith only [hu])
  obtain ⟨L,_,φ,hφ,hL⟩ := (isCompact_closedBall _ _).tendsto_subseq hk
  have hmono : StrictMono (fun n => φ n + m) := fun _ _ h => Nat.add_lt_add_right (hφ h) m
  have hlim := hl.comp hmono.tendsto_atTop
  have cJ : Continuous (fun M : Matrix G H ℂ => M * J) := by fun_prop
  have c₁ : Continuous (fun M : Matrix G H ℂ => M * Mᴴ) := by fun_prop
  have c₂ : Continuous (fun M : Matrix G H ℂ => M * A * Mᴴ) := by fun_prop
  refine ⟨L, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique ((cJ.tendsto L).comp hL)
    exact tendsto_const_nhds.congr (fun n => (hK (φ n+m)).symm)
  · exact le_of_tendsto_of_tendsto ((c₁.tendsto L).comp hL) ((continuous_fst.tendsto l).comp hlim)
      (Eventually.of_forall fun n => h₁ (φ n+m))
  · exact le_of_tendsto_of_tendsto ((c₂.tendsto L).comp hL) ((continuous_snd.tendsto l).comp hlim)
      (Eventually.of_forall fun n => h₂ (φ n+m))

omit [Fintype G] [DecidableEq G] [DecidableEq H] in
theorem binUpper_mix (hA : A.PosSemidef) {X Y : Matrix G G ℂ}
    {K L : Matrix G H ℂ} (hk : K * A * Kᴴ ≤ X) (hl : L * A * Lᴴ ≤ Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    (a • K + b • L) * A * (a • K + b • L)ᴴ ≤ a • X + b • Y := by
  let M := a • K + b • L
  have hp := (((Matrix.le_iff.mp hk).add
    (hA.mul_mul_conjTranspose_same (K-M))).smul ha).add
    (((Matrix.le_iff.mp hl).add (hA.mul_mul_conjTranspose_same (L-M))).smul hb)
  have h₁ : a • (K*A*Mᴴ) + b • (L*A*Mᴴ) = M*A*Mᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.smul_mul b, ← Matrix.add_mul,
      ← Matrix.smul_mul, ← Matrix.smul_mul b, ← Matrix.add_mul]
  have h₂ : a • (M*A*Kᴴ) + b • (M*A*Lᴴ) = M*A*Mᴴ := by
    rw [← Matrix.mul_smul, ← Matrix.mul_smul _ b, ← Matrix.mul_add]
    congr 1
    simp only [M, conjTranspose_add, conjTranspose_smul, star_trivial]
  have h₃ : a • (M*A*Mᴴ) + b • (M*A*Mᴴ) = M*A*Mᴴ := by
    rw [← add_smul, hab, one_smul]
  rw [Matrix.le_iff]
  convert hp using 1
  change a • X + b • Y - M*A*Mᴴ = _
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add]
  calc
    _ = a • X + b • Y - (a • (K*A*Mᴴ) + b • (L*A*Mᴴ)) -
          (a • (M*A*Kᴴ) + b • (M*A*Lᴴ)) + (a • (M*A*Mᴴ) + b • (M*A*Mᴴ)) := by
      rw [h₁,h₂,h₃]
      abel
    _ = _ := by abel

omit [Fintype G] [Fintype W] [DecidableEq G] [DecidableEq W] in
theorem binUpper_convex (hA : A.PosSemidef) (J : Matrix H W ℂ) (V : Matrix G W ℂ) :
    Convex ℝ (binUpper A J V) := by
  rintro x ⟨K,hK,h₁,h₂⟩ y ⟨L,hL,h₃,h₄⟩ a b ha hb hab
  refine ⟨a • K + b • L, ?_, ?_, binUpper_mix hA h₂ h₄ ha hb hab⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hK, hL, ← add_smul, hab, one_smul]
  · change _ ≤ a • x.1 + b • y.1
    simpa only [Matrix.mul_one] using
      binUpper_mix (A := (1 : Matrix H H ℂ)) PosSemidef.one
        (K := K) (L := L) (X := x.1) (Y := y.1)
        (by simpa only [Matrix.mul_one] using h₁)
        (by simpa only [Matrix.mul_one] using h₃) ha hb hab


omit [Fintype G] [DecidableEq G] [DecidableEq H] in
/-- Testing the separating functional on rays detects both positive cones. -/
theorem binUpper_nonneg (hJ : Jᴴ * J = 1)
    {f : (Matrix G G ℂ × Matrix G G ℂ) →L[ℝ] ℝ} {u : ℝ}
    (hf : ∀ x ∈ binUpper A J V, u < f x)
    {X Y : Matrix G G ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ f (X,Y) := by
  let K := V * Jᴴ
  have he : K * J = V := by rw [show K = V * Jᴴ from rfl, Matrix.mul_assoc, hJ, Matrix.mul_one]
  let Z := (K * Kᴴ, K * A * Kᴴ)
  have h : u < f Z := hf Z ⟨K,he,le_rfl,le_rfl⟩
  by_contra! ht
  let r := (f Z - u) / (-f (X,Y))
  have hr : 0 < r := div_pos (sub_pos.mpr h) (neg_pos.mpr ht)
  have hz : Z + r • (X,Y) ∈ binUpper A J V := by
    refine ⟨K,he,?_,?_⟩
    · exact le_add_of_nonneg_right (hx.smul hr.le).nonneg
    · exact le_add_of_nonneg_right (hy.smul hr.le).nonneg
  have hh := hf _ hz
  rw [map_add, map_smul, smul_eq_mul] at hh
  have hmul : r * (-f (X,Y)) = f Z - u := div_mul_cancel₀ _ (neg_pos.mpr ht).ne'
  linarith only [hmul,hh]

end QuantumCommon
