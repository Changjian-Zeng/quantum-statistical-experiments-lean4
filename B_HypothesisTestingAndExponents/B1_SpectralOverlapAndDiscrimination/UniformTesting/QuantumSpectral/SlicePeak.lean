import QuantumSpectral.SliceCritical
import QuantumSpectral.TensorConcat

/-! When the two trace maxima lie on a common ray, even singular families have an
exact finite-block formula. This argument needs neither compactness nor a uniform
interior ball. The logarithmic trace caps on the two sides may differ. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S R : Set (Space m)} {Z : Space m} {a b : ℝ}

/-- The trace cap exp a is attained on the specified ray when Z has unit trace. -/
structure TracePeak (S : Set (Space m)) (Z : Space m) (a : ℝ) : Prop where
  positive : ∀ X ∈ S, X.PosSemidef
  cap : ∀ X ∈ S, X.trace.re ≤ Real.exp a
  member : (Real.exp a : ℂ) • Z ∈ S

private theorem peak_rows (p : TracePeak S Z a) (d : ℝ) (n : ℕ) :
    IsPositiveFamily (blockRows S d n) ∧
    (∀ H ∈ blockRows S d n, H.trace.re ≤ scale (d+a) n) ∧
    (scale (d+a) n : ℂ) • matTensorPow Z n ∈ blockRows S d n := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨X,hX,rfl⟩
    exact (tensor_positive (p.positive X hX) n).smul
      (Complex.zero_le_real.mpr (scale_pos d n).le)
  · rintro _ ⟨X,hX,rfl⟩
    have hp := Complex.nonneg_iff.mp (p.positive X hX).trace_nonneg
    have he : X.trace = (X.trace.re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hp.2.symm
    rw [trace_smul,matTensorPow_trace,he,smul_eq_mul,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re,scale_plus]
    apply mul_le_mul_of_nonneg_left _ (scale_pos d n).le
    rw [scale,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp.1 (p.cap X hX) n
  · refine ⟨_,p.member,?_⟩
    change (scale d n : ℂ) • matTensorPow ((Real.exp a : ℂ) • Z) n = _
    rw [word_scale,smul_smul,← Complex.ofReal_mul,scale_plus]

theorem peak_loss (hz : Z.PosSemidef) (tr : Z.trace = 1)
    (p : TracePeak S Z a) (q : TracePeak R Z b) (d r : ℝ) (n : ℕ) :
    blockLoss S R d r n = min (scale (d+a) n) (scale (r+b) n) := by
  obtain ⟨ps,ls,left⟩ := peak_rows p d n
  obtain ⟨pr,lr,right⟩ := peak_rows q r n
  have hu : Allows (blockRows S d n) (blockRows R r n) (scale (d+a) n) := by
    refine ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,?_⟩
    intro H h G _
    simpa [risk] using ls H h
  have hv : Allows (blockRows S d n) (blockRows R r n) (scale (r+b) n) := by
    refine ⟨1,⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩,?_⟩
    intro H _ G h
    simpa [risk] using lr G h
  apply le_antisymm
  · exact le_min (Allows.loss_le ps pr ⟨_,left⟩ ⟨_,right⟩ hu)
      (Allows.loss_le ps pr ⟨_,left⟩ ⟨_,right⟩ hv)
  unfold blockLoss loss
  refine le_csInf ⟨_,hu⟩ ?_
  rintro x ⟨T,ht,bound⟩
  have u := bound _ left _ right
  simp only [risk,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at u
  have total : (matTensorPow Z n * (1-T)).trace.re + (matTensorPow Z n * T).trace.re = 1 := by
    rw [← Complex.add_re,← trace_add,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
    simp [matTensorPow_trace,tr]
  refine le_trans ?_ u
  have pa := tensor_positive hz n
  have sum := add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left (scale (d+a) n) (scale (r+b) n))
      (trace_pair pa ht.2))
    (mul_le_mul_of_nonneg_right (min_le_right (scale (d+a) n) (scale (r+b) n))
      (trace_pair pa ht.1))
  rwa [← mul_add,total,mul_one] at sum

private theorem peak_root {X : Space m} (d : ℝ) (h : X.PosSemidef) :
    rootAt d X * (rootAt d X)ᴴ = (Real.exp d : ℂ) • X ∧
    (rootAt d X)ᴴ * rootAt d X = (Real.exp d : ℂ) • X := by
  have hp := h.smul (Complex.zero_le_real.mpr (Real.exp_pos d).le)
  have hh : (rootAt d X)ᴴ = rootAt d X :=
    (CFC.sqrt_nonneg ((Real.exp d : ℂ) • X)).posSemidef.isHermitian
  rw [hh]
  exact ⟨CFC.sqrt_mul_sqrt_self _ hp.nonneg,CFC.sqrt_mul_sqrt_self _ hp.nonneg⟩

private theorem peak_half (x : ℝ) : Real.exp (x/2)^2 = Real.exp x := by
  rw [pow_two,← Real.exp_add,add_halves]

private theorem peak_ball (hz : Z.PosSemidef) (tr : Z.trace = 1)
    {d t : ℝ} (ht : 0 ≤ t) (le : t ≤ Real.exp (d/2)) :
    (t : ℂ) • Z ∈ ballLeft (rootAt d Z) ∧ (t : ℂ) • Z ∈ ballRight (rootAt d Z) := by
  obtain ⟨l,r⟩ := peak_root d hz
  let w := t / Real.exp d
  have den := Real.exp_pos d
  have val : w * Real.exp d = t := div_mul_cancel₀ _ den.ne'
  have bound : w * t ≤ 1 := by
    unfold w
    rw [div_mul_eq_mul_div, ← pow_two, div_le_one den, ← peak_half d]
    exact pow_le_pow_left₀ ht le _
  let U := (w : ℂ) • (rootAt d Z)ᴴ
  have small : sq U ≤ 1 := by
    unfold U sq
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, l, trace_smul,
      trace_smul, trace_smul, tr, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      ← Complex.ofReal_mul, val, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact bound
  refine ⟨⟨U,small,?_⟩,⟨U,small,?_⟩⟩
  · unfold U
    rw [Matrix.mul_smul, l, smul_smul, ← Complex.ofReal_mul, val]
  · unfold U
    rw [Matrix.smul_mul, r, smul_smul, ← Complex.ofReal_mul, val]

private theorem peak_endpoint {W X : Space m} {d t : ℝ} (hx : X.PosSemidef)
    (cap : X.trace.re ≤ Real.exp a) (tx : W.trace = (t:ℂ))
    (inside : W ∈ ballLeft (rootAt d X) ∨ W ∈ ballRight (rootAt d X)) :
    t ≤ Real.exp ((d+a)/2) := by
  obtain ⟨l,r⟩ := peak_root d hx
  have bound : ‖W.trace‖^2 ≤ Real.exp d * X.trace.re := by
    rcases inside with h|h
    · have z := eval_left (n := 1) 1 _ _ h
      simpa only [evalWord,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,l,
        matTensorPow_trace,pow_one,trace_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using z
    · have z := eval_right (n := 1) 1 _ _ h
      simpa only [evalWord,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,r,
        matTensorPow_trace,pow_one,trace_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using z
  rw [tx,Complex.norm_real,Real.norm_eq_abs,sq_abs] at bound
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [peak_half,Real.exp_add]
  exact bound.trans (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le)

private theorem peak_mem (p : TracePeak S Z a) (d : ℝ) :
    rootAt (d+a) Z ∈ rootAt d '' S := by
  refine ⟨_,p.member,?_⟩
  rw [rootAt,rootAt,smul_smul,← Complex.ofReal_mul,Real.exp_add]

theorem peak_radius (hz : Z.PosSemidef) (tr : Z.trace = 1)
    (p : TracePeak S Z a) (q : TracePeak R Z b) (d r : ℝ) :
    pathRadius S R d r = min (Real.exp ((d+a)/2)) (Real.exp ((r+b)/2)) := by
  let t := min (Real.exp ((d+a)/2)) (Real.exp ((r+b)/2))
  have tp : 0 < t := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have upper : ∀ u ∈ insert (0:ℝ) {u | 0 < u ∧ pathAt S R d r u}, u ≤ t := by
    rintro u (h|⟨_,x,hx,y,hy,γ,hγ⟩)
    · exact h.trans_le tp.le
    obtain ⟨_,⟨X,hX,rfl⟩,l⟩ := mem_iUnion₂.mp hx
    obtain ⟨_,⟨Y,hY,rfl⟩,u'⟩ := mem_iUnion₂.mp hy
    have tx : x.trace = (u:ℂ) := by simpa using (hγ 0).2
    have ty : y.trace = (u:ℂ) := by simpa using (hγ 1).2
    exact le_min (peak_endpoint (p.positive X hX) (p.cap X hX) tx (.inl l))
      (peak_endpoint (q.positive Y hY) (q.cap Y hY) ty (.inr u'))
  have L : (t:ℂ) • Z ∈ leftDomain (rootAt d '' S) :=
    mem_iUnion₂.mpr ⟨_,peak_mem p d,(peak_ball hz tr tp.le (min_le_left _ _)).1⟩
  have H : (t:ℂ) • Z ∈ rightDomain (rootAt r '' R) :=
    mem_iUnion₂.mpr ⟨_,peak_mem q r,(peak_ball hz tr tp.le (min_le_right _ _)).2⟩
  unfold pathRadius
  apply le_antisymm (csSup_le (insert_nonempty _ _) upper)
  refine le_csSup ⟨t,fun _ h => upper _ h⟩ (Or.inr ⟨tp,_,L,_,H,Path.refl _,fun _ => ?_⟩)
  exact ⟨fun _ _ _ bound => bound _ (Or.inl L),
    by change ((t:ℂ) • Z).trace = (t:ℂ); rw [trace_smul,tr,smul_eq_mul,mul_one]⟩

theorem peak_power_loss (hz : Z.PosSemidef) (tr : Z.trace = 1)
    (p : TracePeak S Z a) (q : TracePeak R Z b) (d r : ℝ) (n : ℕ) :
    blockLoss S R d r n = pathRadius S R d r ^ (2*n) := by
  have eq (u : ℝ) : Real.exp (u/2)^(2*n) = scale u n := by
    rw [pow_mul,peak_half,scale,Real.exp_nat_mul]
  rw [peak_loss hz tr p q,peak_radius hz tr p q,← eq (d+a),← eq (r+b)]
  rcases le_total (Real.exp ((d+a)/2)) (Real.exp ((r+b)/2)) with h|h
  · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (Real.exp_pos _).le h _)]
  · rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ (Real.exp_pos _).le h _)]

end QuantumSpectral

#print axioms QuantumSpectral.TracePeak
#print axioms QuantumSpectral.peak_loss
#print axioms QuantumSpectral.peak_radius
#print axioms QuantumSpectral.peak_power_loss
