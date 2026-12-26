import QuantumSpectral.FiniteLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A state occurring on both sides gives an exact radius and block loss. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped ComplexOrder MatrixOrder Topology

variable {m : ℕ} {S R : Set (Space m)}

private theorem half_exp_square (d : ℝ) : Real.exp (d/2)^2 = Real.exp d := by
  rw [pow_two, ← Real.exp_add, add_halves]

private theorem shared_balls {Z : Space m} (hz : Z.PosDef) (tr : Z.trace = 1)
    {d t : ℝ} (ht : 0 ≤ t) (le : t ≤ Real.exp (d/2)) :
    (t : ℂ) • Z ∈ ballLeft (rootAt d Z) ∧ (t : ℂ) • Z ∈ ballRight (rootAt d Z) := by
  obtain ⟨l,r,_⟩ := root_both d hz
  let a := t / Real.exp d
  have den := Real.exp_pos d
  have val : a * Real.exp d = t := div_mul_cancel₀ _ den.ne'
  have bound : a * t ≤ 1 := by
    unfold a
    rw [div_mul_eq_mul_div, ← pow_two, div_le_one den, ← half_exp_square d]
    exact pow_le_pow_left₀ ht le _
  let U := (a : ℂ) • (rootAt d Z)ᴴ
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

private theorem shared_trace_bound {Z X : Space m} {d t : ℝ} (hx : X.PosDef)
    (tr : X.trace = 1) (tx : Z.trace = (t:ℂ))
    (inside : Z ∈ ballLeft (rootAt d X) ∨ Z ∈ ballRight (rootAt d X)) :
    t ≤ Real.exp (d/2) := by
  obtain ⟨l,r,_⟩ := root_both d hx
  have bound : ‖Z.trace‖^2 ≤ Real.exp d := by
    rcases inside with a|a
    · have b := eval_left (n := 1) 1 _ _ a
      simpa only [evalWord,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,l,
        matTensorPow_trace,pow_one,trace_smul,tr,smul_eq_mul,mul_one,Complex.ofReal_re] using b
    · have b := eval_right (n := 1) 1 _ _ a
      simpa only [evalWord,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,r,
        matTensorPow_trace,pow_one,trace_smul,tr,smul_eq_mul,mul_one,Complex.ofReal_re] using b
  rw [tx,Complex.norm_real,Real.norm_eq_abs,sq_abs,← half_exp_square d] at bound
  exact le_of_sq_le_sq bound (Real.exp_pos _).le

theorem shared_radius (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    (trS : ∀ X ∈ S, X.trace = 1) (trR : ∀ Y ∈ R, Y.trace = 1)
    (common : ∃ Z, Z ∈ S ∧ Z ∈ R) (d r : ℝ) :
    pathRadius S R d r = min (Real.exp (d/2)) (Real.exp (r/2)) := by
  let t := min (Real.exp (d/2)) (Real.exp (r/2))
  have tp : 0 < t := lt_min (Real.exp_pos _) (Real.exp_pos _)
  apply le_antisymm
  · refine csSup_le ⟨0, mem_insert _ _⟩ ?_
    rintro u (h|⟨_,x,hx,y,hy,γ,hγ⟩)
    · exact h.trans_le tp.le
    obtain ⟨_,⟨X,hX,rfl⟩,a⟩ := mem_iUnion₂.mp hx
    obtain ⟨_,⟨Y,hY,rfl⟩,b⟩ := mem_iUnion₂.mp hy
    have tx : x.trace = (u:ℂ) := by simpa using (hγ 0).2
    have ty : y.trace = (u:ℂ) := by simpa using (hγ 1).2
    exact le_min (shared_trace_bound (hs X hX) (trS X hX) tx (.inl a))
      (shared_trace_bound (hr Y hY) (trR Y hY) ty (.inr b))
  obtain ⟨_,_,_,_,_,upper,_⟩ := path_lower ks kr ns nr hs hr d r
  obtain ⟨Z,hz,hw⟩ := common
  have a : (t:ℂ) • Z ∈ leftDomain (rootAt d '' S) :=
    mem_iUnion₂.mpr ⟨_,⟨Z,hz,rfl⟩,(shared_balls (hs Z hz) (trS Z hz) tp.le (min_le_left _ _)).1⟩
  have b : (t:ℂ) • Z ∈ rightDomain (rootAt r '' R) :=
    mem_iUnion₂.mpr ⟨_,⟨Z,hw,rfl⟩,(shared_balls (hr Z hw) (trR Z hw) tp.le (min_le_right _ _)).2⟩
  refine upper t ⟨_,a,_,b,Path.refl _,fun _ => ?_⟩
  exact ⟨fun _ _ _ bound => bound _ (Or.inl a),
    by change ((t:ℂ) • Z).trace = (t:ℂ); rw [trace_smul,trS Z hz,smul_eq_mul,mul_one]⟩


private theorem weighted_trace {Z : Space m} (tr : Z.trace = 1) (d : ℝ) (n : ℕ) :
    ((scale d n : ℂ) • matTensorPow Z n).trace.re = scale d n := by
  rw [trace_smul, matTensorPow_trace, tr, one_pow, smul_eq_mul, mul_one, Complex.ofReal_re]

theorem shared_loss (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    (trS : ∀ X ∈ S, X.trace = 1) (trR : ∀ Y ∈ R, Y.trace = 1)
    (common : ∃ Z, Z ∈ S ∧ Z ∈ R) (d r : ℝ) (n : ℕ) :
    blockLoss S R d r n = min (scale d n) (scale r n) := by
  have ps := positive_left (rootAt d '' S) n
  have pr := positive_right (rootAt r '' R) n
  rw [left_root S hs] at ps
  rw [right_root R hr] at pr
  apply le_antisymm
  · apply le_min
    · refine Allows.loss_le ps pr (ns.image _) (nr.image _)
        ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,?_⟩
      rintro _ ⟨X,hX,rfl⟩ G _
      rw [risk,sub_zero,Matrix.mul_one,Matrix.mul_zero,trace_zero,Complex.zero_re,add_zero,
        weighted_trace (trS X hX)]
    · refine Allows.loss_le ps pr (ns.image _) (nr.image _)
        ⟨1,⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩,?_⟩
      rintro H _ _ ⟨Y,hY,rfl⟩
      rw [risk,sub_self,Matrix.mul_zero,trace_zero,Complex.zero_re,zero_add,Matrix.mul_one,
        weighted_trace (trR Y hY)]
  obtain ⟨T,ht,bound⟩ := block_optimal ks kr ns nr hs hr d r n
  obtain ⟨Z,hz,hw⟩ := common
  let A := matTensorPow Z n
  have pa : A.PosSemidef := by
    have a : (scale 0 n : ℂ) • A ∈ blockRows S 0 n := ⟨Z,hz,rfl⟩
    rw [← left_root S hs] at a
    simpa [scale] using positive_left _ n _ a
  have left : (scale d n : ℂ) • A ∈ blockRows S d n := ⟨Z,hz,rfl⟩
  have right : (scale r n : ℂ) • A ∈ blockRows R r n := ⟨Z,hw,rfl⟩
  have h := bound _ left _ right
  simp only [risk,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have total : (A * (1-T)).trace.re + (A*T).trace.re = 1 := by
    rw [← Complex.add_re,← trace_add,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
    simp [A, matTensorPow_trace, trS Z hz]
  refine le_trans ?_ h
  have sum := add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left (scale d n) (scale r n)) (trace_pair pa ht.2))
    (mul_le_mul_of_nonneg_right (min_le_right (scale d n) (scale r n)) (trace_pair pa ht.1))
  rwa [← mul_add,total,mul_one] at sum

theorem shared_limit (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    (trS : ∀ X ∈ S, X.trace = 1) (trR : ∀ Y ∈ R, Y.trace = 1)
    (common : ∃ Z, Z ∈ S ∧ Z ∈ R) (d r : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((pathRadius S R d r)^2)) := by
  rw [shared_radius ks kr ns nr hs hr trS trR common]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [shared_loss ks kr ns nr hs hr trS trR common, one_div]
  rcases le_total d r with le | le
  · have step : scale d n ≤ scale r n :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (by positivity))
    rw [min_eq_left step, min_eq_left (Real.exp_le_exp.mpr (by linarith)), half_exp_square,
      scale, Real.exp_nat_mul, Real.pow_rpow_inv_natCast (Real.exp_pos _).le hn.ne']
  · have step : scale r n ≤ scale d n :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (by positivity))
    rw [min_eq_right step, min_eq_right (Real.exp_le_exp.mpr (by linarith)), half_exp_square,
      scale, Real.exp_nat_mul, Real.pow_rpow_inv_natCast (Real.exp_pos _).le hn.ne']

end QuantumSpectral
