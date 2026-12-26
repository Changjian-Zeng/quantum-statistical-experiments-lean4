import FlagCenter

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


omit [DecidableEq I] in
theorem max_ratio (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (ne : X ≠ Y) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ r • X ≤ Y ∧
      ∀ u : ℝ, 0 ≤ u → u • X ≤ Y → u ≤ r := by
  let K := {u : ℝ | u • X ≤ Y}
  have l (u : ℝ) (h : u • X ≤ Y) : u ≤ 1 := by
    have p := (Complex.nonneg_iff.mp (sub_nonneg.mpr h).posSemidef.trace_nonneg).1
    simpa [trace_sub,trace_smul,tx,ty,Complex.real_smul] using p
  have c : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have a : (Set.Icc (0:ℝ) 1 ∩ K).Nonempty :=
    ⟨0,⟨le_rfl,zero_le_one⟩,show (0:ℝ) • X ≤ Y by simpa using hy.nonneg⟩
  obtain ⟨r,⟨⟨hr,w⟩,p⟩,g⟩ := (isCompact_Icc.inter_right c).exists_isMaxOn a continuousOn_id
  refine ⟨r,hr,lt_of_le_of_ne w ?_,p,fun u b k => g (show u ∈ Set.Icc (0:ℝ) 1 ∩ K from
    ⟨⟨b,l u k⟩,k⟩)⟩
  intro e
  have k : r • X ≤ Y := p
  rw [e,one_smul] at k
  exact ne (sub_eq_zero.mp ((sub_nonneg.mpr k).posSemidef.trace_eq_zero_iff.mp
    (by rw [trace_sub,tx,ty,sub_self]))).symm

omit [DecidableEq I] in
theorem ray_witness (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hr : 0 ≤ r) (h : ¬r • X ≤ Y) :
    ∃ (E : Matrix I I ℂ) (q : ℝ), E.PosSemidef ∧ 0 ≤ q ∧ q < r ∧
      (X*E).trace = 1 ∧ (Y*E).trace = q := by
  have k : ∃ v : I → ℂ, (star v ⬝ᵥ Y *ᵥ v).re < r * (star v ⬝ᵥ X *ᵥ v).re := by
    by_contra! a
    apply h
    apply sub_nonneg.mp
    apply Matrix.nonneg_iff_posSemidef.mpr
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (hy.isHermitian.sub (hx.smul hr).isHermitian) fun v => ?_
    rw [sub_mulVec,dotProduct_sub,sub_nonneg]
    have b := (hx.smul hr).dotProduct_mulVec_nonneg v
    refine Complex.le_def.mpr ⟨?_,(Complex.nonneg_iff.mp b).2.symm.trans
      (Complex.nonneg_iff.mp (hy.dotProduct_mulVec_nonneg v)).2⟩
    rw [smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact a v
  obtain ⟨v,e⟩ := k
  let w (A : Matrix I I ℂ) := (star v ⬝ᵥ A *ᵥ v).re
  let D := vecMulVec v (star v)
  have y : 0 ≤ w Y := (Complex.nonneg_iff.mp (hy.dotProduct_mulVec_nonneg v)).1
  have a : 0 < w X := pos_of_mul_pos_right (y.trans_lt e) hr
  have b (Z : Matrix I I ℂ) (hz : Z.PosSemidef) :
      (Z * ((w X)⁻¹ • D)).trace = ((w Z / w X : ℝ) : ℂ) := by
    have t : star v ⬝ᵥ Z *ᵥ v = (w Z : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hz.dotProduct_mulVec_nonneg v)).2.symm
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,div_eq_inv_mul,
      Complex.ofReal_mul]
    unfold D
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,t]
  exact ⟨(w X)⁻¹ • D,w Y/w X,
    (posSemidef_vecMulVec_self_star v).smul (inv_pos.mpr a).le,
    div_nonneg y a.le,(div_lt_iff₀ a).mpr e,
    by rw [b X hx,div_self a.ne',Complex.ofReal_one],b Y hy⟩

omit [DecidableEq I] in
theorem in_face (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : ¬Exclusive X Y) : InFace Y X := by
  intro M z
  have u := congrArg Matrix.conjTranspose z
  rw [conjTranspose_mul,hy.isHermitian.eq,conjTranspose_zero] at u
  have v : X * Mᴴ = 0 := by
    ext i j
    have e : Y *ᵥ (Mᴴ.col j) = 0 := by
      ext k
      simpa [Matrix.mul_apply,mulVec,dotProduct] using congrArg (fun A => A k j) u
    have g : X *ᵥ (Mᴴ.col j) = 0 := by_contra fun b => h ⟨_,e,b⟩
    exact congrFun g i
  simpa [hx.isHermitian.eq] using congrArg Matrix.conjTranspose v

theorem lower_exists (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (h : ¬Exclusive X Y) :
    ∃ r : ℝ, 0 < r ∧ r • X ≤ Y := by
  obtain ⟨S,W,m,_,hm,i,b,k⟩ := spectral_range hy (by rw [ty]; exact one_ne_zero)
  have a := trace_bound hx (show X.trace.re ≤ 1 by rw [tx,Complex.one_re])
  rw [one_smul] at a
  have v := ((sub_nonneg.mpr a).posSemidef.conjTranspose_mul_mul_same W).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,i,sub_nonneg] at v
  have g := (smul_le_smul_of_nonneg_left v hm.le).trans b
  have l := ((sub_nonneg.mpr g).posSemidef.mul_mul_conjTranspose_same W).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    lift_face k hx.isHermitian (in_face hx hy h),
    lift_face k hy.isHermitian (show InFace Y Y from fun _ u => u),sub_nonneg] at l
  exact ⟨m,hm,l⟩

end SlopeSufficiency
