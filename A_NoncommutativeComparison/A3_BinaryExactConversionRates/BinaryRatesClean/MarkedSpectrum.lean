import ChannelRate
noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerResolvent WindowBridge
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 3000000

variable {H F M : Type}

def marked (X : Sq H) (q : ℝ) : Sq (H ⊕ Unit) :=
  Matrix.fromBlocks (q • X) 0 0 ((1-q) • (1 : Sq Unit))

def incl (J : Matrix H F ℂ) : Matrix (H ⊕ Unit) F ℂ := Matrix.fromRows J 0

def markedVal (v : M → ℝ) (q : ℝ) : M ⊕ Unit → ℝ :=
  Sum.elim (fun i => q * v i) (fun _ => 1-q)

def markedProj (S : M → Sq H) : M ⊕ Unit → Sq (H ⊕ Unit) :=
  Sum.elim (fun i => blk (S i) 0) (fun _ => blk 0 1)

variable [Fintype H] [Fintype M] {X : Sq H} {J : Matrix H F ℂ}
    {v : M → ℝ} {S : M → Sq H} {C t : ℝ}

theorem marked_state {q : ℝ} (hx : IsQuantumState X) (hq : 0 < q) (hl : q < 1/2) :
    IsQuantumState (marked X q) := by
  change IsQuantumState (blk (q • X) ((1-q) • (1:Sq Unit)))
  refine ⟨blk_posSemidef (hx.1.smul hq.le) (Matrix.PosSemidef.one.smul
    (show (0:ℝ) ≤ 1-q by linarith)),?_⟩
  simp [blk_trace,trace_smul,hx.2,trace_one,← Complex.coe_smul]

omit [Fintype M] in
theorem marked_bounds {q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hl : q < 1/2)
    (hv : ∀ i, v i ∈ Set.Icc (exp (-C)) 1) (i : M ⊕ Unit) :
    markedVal v q i ∈ Set.Icc (exp (-(C-log q))) 1 := by
  have e : exp (-(C-log q)) = q * exp (-C) := by
    rw [neg_sub,sub_eq_add_neg,exp_add,exp_log hq]
  rw [e]
  rcases i with i|i
  · change q * v i ∈ Set.Icc _ _
    exact ⟨mul_le_mul_of_nonneg_left (hv i).1 hq.le,
      (mul_le_of_le_one_right hq.le (hv i).2).trans (by linarith)⟩
  · change 1-q ∈ Set.Icc _ _
    have m : exp (-C) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact ⟨(mul_le_of_le_one_right hq.le m).trans (by linarith),by linarith⟩

theorem marked_spectrum {q : ℝ} (hx : AtSpectrum X v S) (hq : 0 < q) (hl : q < 1/2)
    (hv : ∀ i, v i ≤ 1) :
    AtSpectrum (marked X q) (markedVal v q) (markedProj S) := by
  have sep (i : M) : q * v i < 1 - q :=
    (mul_le_of_le_one_right hq.le (hv i)).trans_lt (by linarith)
  constructor
  · rintro (i|i)
    · exact mul_pos hq (hx.pos i)
    · change 0 < 1-q
      linarith
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (hx.inj (mul_left_cancel₀ hq.ne' eq))
    · exact False.elim ((sep i).ne eq)
    · exact False.elim ((sep j).ne eq.symm)
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  · rintro (i|i)
    · change (blk (S i) (0 : Sq Unit))ᴴ = _
      rw [blk_star,(hx.herm i).eq,conjTranspose_zero]
      rfl
    · change (blk (0 : Sq H) (1 : Sq Unit))ᴴ = _
      rw [blk_star,conjTranspose_zero,conjTranspose_one]
      rfl
  · rintro (i|i) <;> simp [markedProj,blk_mul,hx.idem]
  · rintro (i|i) eq
    · apply hx.ne i
      ext x y : 1
      exact congrArg (fun A : Sq (H ⊕ Unit) => A (.inl x) (.inl y)) eq
    · have bad := congrArg (fun A : Sq (H ⊕ Unit) => A (.inr ()) (.inr ())) eq
      simp [markedProj,blk] at bad
  · rintro (i|i) (j|j) ne
    · have diff : i ≠ j := fun e => ne (congrArg Sum.inl e)
      simp [markedProj,blk,fromBlocks_multiply,hx.orth i j diff]
    · simp [markedProj,blk,fromBlocks_multiply]
    · simp [markedProj,blk,fromBlocks_multiply]
    · exact False.elim (ne (congrArg Sum.inr (Subsingleton.elim i j)))
  · rw [Fintype.sum_sum_type]
    ext (x|x) (y|y) : 1
    · have he := congrArg (fun A : Sq H => A x y) hx.expand
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
      simp [markedVal,markedProj,marked,blk,Matrix.sum_apply,Complex.real_smul,← he,
        Finset.mul_sum,mul_assoc]
    · simp [markedVal,markedProj,marked,blk,Matrix.sum_apply]
    · simp [markedVal,markedProj,marked,blk,Matrix.sum_apply]
    · simp [markedVal,markedProj,marked,blk,Matrix.sum_apply,← Complex.coe_smul]

omit [Fintype H] in
theorem marked_complete [DecidableEq H] (he : ∑ i, S i = 1) :
    ∑ i, markedProj S i = 1 := by
  rw [Fintype.sum_sum_type]
  ext (x|x) (y|y) : 1
  · have h := congrArg (fun A : Sq H => A x y) he
    simpa [markedProj,blk,Matrix.sum_apply,Matrix.one_apply] using h
  · simp [markedProj,blk,Matrix.sum_apply]
  · simp [markedProj,blk,Matrix.sum_apply]
  · simp [markedProj,blk,Matrix.sum_apply]

theorem incl_effect (J : Matrix H F ℂ) (A : Sq H) (B : Sq Unit) :
    (incl J)ᴴ * blk A B * incl J = Jᴴ * A * J := by
  simp [incl,blk,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_assoc,fromBlocks_mul_fromRows,fromCols_mul_fromRows]

theorem marked_power (J : Matrix H F ℂ) (S : M → Sq H) (hv : ∀ i, 0 < v i)
    {q : ℝ} (hq : 0 < q) (s : ℝ) :
    powerSum (effect (incl J) (markedProj S)) (markedVal v q) s =
      exp (-s*log q) • powerSum (effect J S) v s := by
  rw [powerSum,powerSum,Fintype.sum_sum_type,Finset.smul_sum]
  simp only [markedVal,markedProj,Sum.elim_inl,Sum.elim_inr,effect,incl_effect,
    Matrix.mul_zero,Matrix.zero_mul,smul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_rpow hq.le (hv i).le,smul_smul,rpow_def_of_pos hq,mul_comm (log q)]

variable {O E U : Type} [Fintype O] [DecidableEq H]
    [Fintype F] [DecidableEq F] [Fintype E] [Fintype U] {R₀ : Matrix O U ℂ} {K : E → Matrix U F ℂ} {B : Sq O}

theorem mark_row (h : ChannelRow X B J R₀ K C t) (hC : 0 ≤ C)
    {q : ℝ} (hq : 0 < q) (hl : q < 1/2) :
    ChannelRow (marked X q) B (incl J) R₀ K (C - log q) (t + log q) := by
  obtain ⟨W,fw,dw,P,Y,T,hp,hb,pt,hy,M',L,fm,fl,v',w,S',Q,hx,hy',hs,hq',vb,wb,hm⟩ := h
  refine ⟨W,fw,dw,P,Y,T,hp,hb,pt,hy,M' ⊕ Unit,L,inferInstance,fl,markedVal v' q,w,
    markedProj S',Q,marked_spectrum hx hq hl (fun i => (vb i).2),hy',
    marked_complete hs,hq',marked_bounds hC hq hl vb,?_,?_⟩
  · have el : log q ≤ 0 := log_nonpos hq.le (by linarith)
    exact fun i => ⟨(exp_le_exp.mpr (by linarith : -(C-log q) ≤ -C)).trans (wb i).1,(wb i).2⟩
  · intro s es ne
    have ha := smul_nonneg (exp_pos (-s*log q)).le (hm s es ne)
    rw [marked_power J S' hx.pos hq, mul_add, exp_add, mul_comm (exp (-s*t)),mul_smul,
      ← smul_sub,smul_comm]
    exact ha

end TernaryLift

#print axioms TernaryLift.marked
#print axioms TernaryLift.incl
#print axioms TernaryLift.markedVal
#print axioms TernaryLift.markedProj
#print axioms TernaryLift.marked_state
#print axioms TernaryLift.marked_bounds
#print axioms TernaryLift.marked_spectrum
#print axioms TernaryLift.marked_complete
#print axioms TernaryLift.incl_effect
#print axioms TernaryLift.marked_power
#print axioms TernaryLift.mark_row
