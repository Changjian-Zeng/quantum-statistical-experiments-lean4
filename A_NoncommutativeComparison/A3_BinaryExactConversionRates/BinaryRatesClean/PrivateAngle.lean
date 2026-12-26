import JointBlock
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D H L P : Type} [Fintype D] [Fintype H] [Fintype L] [Fintype P]
    [DecidableEq D] [DecidableEq H] [DecidableEq L] [DecidableEq P]

omit [DecidableEq H] in
theorem size_iso {A : Matrix H D ℂ} (ha : Aᴴ*A = 1) (x : D → ℂ) :
    jdGramSize (A *ᵥ x) = jdGramSize x := by
  have e := jdGram_size_sq (A *ᵥ x)
  rw [← jdGram_pull,ha,one_mulVec,jdGram_size_sq] at e
  nlinarith [jdGram_size_nonneg x,jdGram_size_nonneg (A *ᵥ x)]

theorem size_split {A : Matrix H D ℂ} (ha : Aᴴ*A = 1) (x : H → ℂ) :
    (jdGramSize (Aᴴ *ᵥ x))^2 + (jdGramSize (jdGramCut A *ᵥ x))^2 = (jdGramSize x)^2 := by
  have e := jdGram_size_sq (jdGramCut A *ᵥ x)
  rw [← jdGram_pull, jdGram_cut_adjoint, jdGram_cut_sq ha, jdGramCut, sub_mulVec,
    one_mulVec, dotProduct_sub, Complex.sub_re, jdGram_size_sq] at e
  have f := jdGram_size_sq (Aᴴ *ᵥ x)
  rw [← jdGram_pull,conjTranspose_conjTranspose] at f
  rw [jdGramCut,sub_mulVec,one_mulVec]
  linarith

omit [DecidableEq H] in
theorem compact_gap (M : Matrix H D ℂ)
    (h : ∀ y, y ≠ 0 → jdGramSize (M *ᵥ y) < jdGramSize y) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ y, jdGramSize (M *ᵥ y) ≤ ρ * jdGramSize y := by
  let T := Matrix.toEuclideanLin M
  let B := Metric.closedBall (0 : EuclideanSpace ℂ D) 1
  obtain ⟨x,hx,mx⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ D) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by norm_num)) T.continuous_of_finiteDimensional.norm.continuousOn
  refine ⟨‖T x‖,norm_nonneg _,?_,?_⟩
  · by_cases e : x = 0
    · simp [e]
    have a : ‖T x‖ < ‖x‖ := h x.ofLp (mt (WithLp.ofLp_eq_zero 2).mp e)
    exact a.trans_le (by simpa using hx)
  · intro y
    let v : EuclideanSpace ℂ D := WithLp.toLp 2 y
    change ‖T v‖ ≤ ‖T x‖ * ‖v‖
    by_cases e : v = 0
    · simp [e]
    have ne := norm_pos_iff.mpr e
    have u : (‖v‖:ℂ)⁻¹ • v ∈ B := by
      simp [B,Metric.mem_closedBall,norm_smul,inv_mul_cancel₀ ne.ne']
    have c : ‖T ((‖v‖:ℂ)⁻¹ • v)‖ ≤ ‖T x‖ := mx u
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,inv_mul_eq_div] at c
    exact (div_le_iff₀ ne).mp c

theorem private_angle {A : Matrix H D ℂ} {B : Matrix H L ℂ}
    {J : Matrix D P ℂ} {U : Matrix L P ℂ}
    (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (hj : Jᴴ*J = 1) (hu : Uᴴ*U = 1)
    (meet : ∀ x y, A *ᵥ x = B *ᵥ y → ∃ z, y = U *ᵥ z) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ y,
      jdGramSize (((jdGramCut J)ᴴ * (Aᴴ * B) * jdGramCut U) *ᵥ y) ≤ ρ * jdGramSize y := by
  apply compact_gap
  intro y hy
  rw [jdGram_cut_adjoint, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  let w := jdGramCut U *ᵥ y
  let x := B *ᵥ w
  have s : jdGramSize x = jdGramSize w := size_iso hb w
  have l : jdGramSize w ≤ jdGramSize y := jdGram_cut_size hu y
  apply lt_of_le_of_lt (jdGram_cut_size hj (Aᴴ *ᵥ x))
  by_contra! bad
  have f := size_split ha x
  have cut : jdGramCut A *ᵥ x = 0 := by
    apply (WithLp.toLp_eq_zero 2).mp
    apply norm_eq_zero.mp
    change jdGramSize (jdGramCut A *ᵥ x) = 0
    nlinarith [jdGram_size_nonneg w, jdGram_size_nonneg (jdGramCut A *ᵥ x)]
  rw [jdGramCut,sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero] at cut
  obtain ⟨z,hz⟩ := meet (Aᴴ *ᵥ x) w cut.symm
  have ew : w = 0 := by
    have q : jdGramCut U *ᵥ w = w := by
      dsimp only [w]
      rw [mulVec_mulVec,jdGram_cut_sq hu]
    rw [← q,hz,mulVec_mulVec,jdGramCut,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      hu,Matrix.mul_one,sub_self,zero_mulVec]
  have xx : x = 0 := by simp [x,ew]
  rw [xx,mulVec_zero] at bad
  simp [jdGramSize] at bad
  exact hy bad

end WindowBridge
#print axioms WindowBridge.size_iso
#print axioms WindowBridge.size_split
#print axioms WindowBridge.compact_gap
#print axioms WindowBridge.private_angle
