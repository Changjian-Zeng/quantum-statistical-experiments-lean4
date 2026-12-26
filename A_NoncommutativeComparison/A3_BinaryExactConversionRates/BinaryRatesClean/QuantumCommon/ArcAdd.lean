import QuantumCommon.ArcProportion
import QuantumCommon.ArcSlackTensor

/-! Composition laws for the oriented invariant. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Fin 3 → Sq ι} {W : Fin 3 → Sq κ}

theorem arcTurn_tensor (hv : ∀ i, State (V i)) (hw : ∀ i, State (W i)) :
    arcTurn (fun i => V i ⊗ₖ W i) = arcTurn V + arcTurn W := by
  have hj (i : Fin 3) : State (V i ⊗ₖ W i) :=
    ⟨(hv i).1.kronecker (hw i).1,by rw [trace_kronecker,(hv i).2,(hw i).2,one_mul]⟩
  obtain ⟨x,b,c,h,g,e⟩ := arcTurn_scores hv
  obtain ⟨y,d,f,s,t,u⟩ := arcTurn_scores hw
  obtain ⟨z,l,m,p,q,a⟩ := arcTurn_scores (V := fun i => V i ⊗ₖ W i) hj
  have H := (arcSlack_unique (indexState_quantum hj) p (arcSlack_tensor h s)).2
  have T : (fun i => (V i ⊗ₖ W i)ᵀ) = fun i => (V i)ᵀ ⊗ₖ (W i)ᵀ := by
    funext i
    ext
    rfl
  have Q := arcSlack_tensor g t
  rw [← T] at Q
  have E := (arcSlack_unique (arcTurn_transpose_state hj) q Q).2
  rw [← a,← e,← u]
  linarith only [H,E]

theorem arcTwist_tensor (hv : ∀ i, State (V i)) (hw : ∀ i, State (W i)) :
    arcTwist (V 0 ⊗ₖ W 0) (V 1 ⊗ₖ W 1) (V 2 ⊗ₖ W 2) =
      arcTwist (V 0) (V 1) (V 2) + arcTwist (W 0) (W 1) (W 2) := by
  have hj (i : Fin 3) : State (V i ⊗ₖ W i) :=
    ⟨(hv i).1.kronecker (hw i).1,by rw [trace_kronecker,(hv i).2,(hw i).2,one_mul]⟩
  apply mul_left_cancel₀ (show Complex.I / 2 ≠ 0 by exact div_ne_zero Complex.I_ne_zero two_ne_zero)
  rw [mul_add,← arcTurn_real hv, ← arcTurn_real hw,
    ← arcTurn_real (V := fun i => V i ⊗ₖ W i) hj, arcTurn_tensor hv hw,Complex.ofReal_add]

theorem arcRelative_scale {A B : Sq ι} (ha : A.PosDef) {w : ℝ} (hw : 0 < w) :
    indexRelative ((w:ℂ) • A) ((w:ℂ) • B) = indexRelative A B := by
  have e : (w ^ ((-1:ℝ)/2)) * w * w ^ ((-1:ℝ)/2) = 1 := by
    rw [mul_comm _ w, mul_assoc,← Real.rpow_add hw]
    norm_num [Real.rpow_neg_one,hw.ne']
  simp only [indexRelative,mpow_scale ha hw,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul, ← Complex.ofReal_mul, ← mul_assoc,e, Complex.ofReal_one,one_smul]

theorem arcTwist_scaleBlock {A B C : Sq ι} (ha : A.PosDef) {w : ℝ} (hw : 0 < w) :
    arcTwist ((w:ℂ) • A) ((w:ℂ) • B) ((w:ℂ) • C) = (w:ℂ) * arcTwist A B C := by
  simp only [arcTwist,arcRelative_scale ha hw,Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem arcTwist_block {A B C : Sq ι} {D E F : Sq κ}
    (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef)
    (hd : D.PosDef) (he : E.PosDef) (hf : F.PosDef) :
    arcTwist (blk A D) (blk B E) (blk C F) = arcTwist A B C + arcTwist D E F := by
  have h (P : Sq ι) (Q : Sq κ) :
      indexRelative (blk A D) (blk P Q) = blk (indexRelative A P) (indexRelative D Q) := by
    simp only [indexRelative,mpow_blk ha hd,blk_mul]
  simp only [arcTwist,h,mlog_blk (indexRelative_pos ha hb) (indexRelative_pos hd he),
    mlog_blk (indexRelative_pos ha hc) (indexRelative_pos hd hf),blk_mul,blk_sub,blk_trace]

theorem arcTurn_mix (hv : ∀ i, State (V i)) (hw : ∀ i, State (W i))
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    arcTurn (fun i => blk ((t:ℂ) • V i) (((1-t:ℝ):ℂ) • W i)) =
      t * arcTurn V + (1-t) * arcTurn W := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  unfold arcTurn
  rw [arcTwist_block (scale_posDef (hv 0).1 a) (scale_posDef (hv 1).1 a)
      (scale_posDef (hv 2).1 a) (scale_posDef (hw 0).1 b) (scale_posDef (hw 1).1 b)
      (scale_posDef (hw 2).1 b),arcTwist_scaleBlock (hv 0).1 a,
      arcTwist_scaleBlock (hw 0).1 b, mul_add, mul_left_comm _ (t:ℂ),
      mul_left_comm _ ((↑(1-t:ℝ)):ℂ),Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]

end QuantumCommon
