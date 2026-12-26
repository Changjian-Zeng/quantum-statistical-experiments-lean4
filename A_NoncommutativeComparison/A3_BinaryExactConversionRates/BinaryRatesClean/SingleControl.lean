import PowerMesh

noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

theorem spectral_chord {s h : ℝ} (hs : 0 < s) (sh : s < h) (z : ℝ) :
    exp (s*z) ≤ (1-s/h) + (s/h)*exp (h*z) ∧
    (1+s/h) + (-(s/h))*exp (h*z) ≤ exp (-s*z) := by
  have hp := hs.trans sh
  have t := div_pos hs hp
  have u := (div_lt_one hp).mpr sh
  have e : s/h * (h*z) = s*z := by field_simp
  have c := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (h*z))
    (sub_nonneg.mpr u.le) t.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add,exp_zero,mul_one,e] at c
  refine ⟨c,?_⟩
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (h*z)) t.le
  linarith only [e,b,add_one_le_exp (-s*z)]

theorem single_chord {s h x L : ℝ} (hx : x ∈ Set.Icc (0:ℝ) L)
    (hp : 0 < h) (lp : 0 ≤ L) (small : h*L ≤ 1/5)
    (hs : 0 < s) (sh : s < h) :
    (1-s/h) + (s/h)*exp (h*x) ≤ exp (s*(x+5*h*L^2)) ∧
    exp (-s*(x+5*h*L^2)) ≤ (1+s/h) + (-(s/h))*exp (h*x) := by
  let D := 5*h*L^2
  obtain ⟨a,b⟩ := hx
  have d : 0 ≤ D := by dsimp [D]; positivity
  have dl : D ≤ L := by
    dsimp [D]
    linarith only [mul_le_mul_of_nonneg_right small lp]
  have xh : h*x ≤ h*L := mul_le_mul_of_nonneg_left b hp.le
  have t := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |h*x| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith))).2
  have upper : (s/h)*exp (h*x) ≤ s/h + s*x + s*h*L^2 := by
    have g : exp (h*x) ≤ 1 + h*x + (h*L)^2 := by
      linarith only [t, pow_le_pow_left₀ (by positivity) xh 2]
    apply (mul_le_mul_of_nonneg_left g (div_pos hs hp).le).trans
    exact le_of_eq (by field_simp)
  have sd : s*(x+D) ≤ 2*s*L := by nlinarith
  have sp : s*L ≤ h*L := mul_le_mul_of_nonneg_right sh.le lp
  have sb : (-s*(x+D))^2 ≤ 4*s*h*L^2 := by
    have k := pow_le_pow_left₀ (by positivity) sd 2
    linarith only [k,mul_le_mul_of_nonneg_right sp (show 0 ≤ s*L by positivity)]
  have t' := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |-s*(x+D)| ≤ 1 by
      rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]
      linarith))).2
  dsimp [D] at sb t'
  constructor
  · linarith only [add_one_le_exp (s*(x+5*h*L^2)),upper,show 0 ≤ s*h*L^2 by positivity]
  · linarith only [upper,sb,t']

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] {P : U → Sq I}
    {x : U → ℝ} {h L : ℝ}

theorem single_control (p : ∀ i, 0 ≤ P i) (pt : ∑ i, P i = 1)
    (px : ∀ i, x i ∈ Set.Icc 0 L) (hp : 0 < h) (lp : 0 ≤ L) (small : h*L ≤ 1/5) :
    SourceControl P x h (5*h*L^2) := by
  have le : (1:Sq I) ≤ expo P x h := by
    rw [← pt]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (one_smul ℝ (P i)).symm.le.trans (smul_le_smul_of_nonneg_right
      (one_le_exp_iff.mpr (mul_nonneg hp.le (px i).1)) (p i))
  have pd : (expo P x h).PosDef := by
    simpa using Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp le)
  obtain ⟨V,fv,v,R,H⟩ := atAngle_spectrum pd.posSemidef
  have rt : ∑ i, R i = 1 := by
    have e := congrArg (fun A : Sq I => A * (expo P x h)⁻¹) H.support
    have inv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit)
    simpa only [Matrix.mul_assoc,inv,Matrix.mul_one] using e
  let z : V → ℝ := fun i => log (v i)/h
  have ze : expo R z h = expo P x h := by
    have t (i : V) : exp (h*z i) = v i := by
      dsimp [z]
      rw [mul_div_cancel₀ _ hp.ne',exp_log (H.pos i)]
    simpa only [expo,binEval,t,Complex.coe_smul] using H.expand
  refine ⟨V,fv,R,z,⟨fun i => H.herm i,H.idem,H.orth,rt⟩,ze.ge,?_⟩
  intro s hs sh
  have rp (i : V) : 0 ≤ R i := (atAngle_proj_pos (H.herm i) (H.idem i)).nonneg
  have aff (a b : ℝ) :
      binEval R (fun i => a + b*exp (h*z i)) = binEval P (fun i => a + b*exp (h*x i)) := by
    rw [binEval_affine,binEval_affine,rt,pt]
    change _ + b • expo R z h = _ + b • expo P x h
    rw [ze]
  let D := 5*h*L^2
  have pos : expo R z s ≤ expo P (fun i => x i+D) s := by
    apply le_trans _ ((aff (1-s/h) (s/h)).le.trans _)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (spectral_chord hs sh (z i)).1 (rp i)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (single_chord (px i) hp lp small hs sh).1 (p i)
  have neg : expo P (fun i => x i+D) (-s) ≤ expo R z (-s) := by
    apply le_trans _ ((aff (1+s/h) (-(s/h))).ge.trans _)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (single_chord (px i) hp lp small hs sh).2 (p i)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (spectral_chord hs sh (z i)).2 (rp i)
  have cancel (u : ℝ) : exp (-u*D) • expo P (fun i => x i+D) u = expo P x u := by
    rw [← expo_shift]
    simp
  unfold Both
  rw [expo_shift,expo_shift]
  exact ⟨(smul_le_smul_of_nonneg_left pos (exp_pos _).le).trans_eq (cancel s),
    (cancel (-s)).symm.le.trans (smul_le_smul_of_nonneg_left neg (exp_pos _).le)⟩

end WindowBridge
#print axioms WindowBridge.spectral_chord
#print axioms WindowBridge.single_chord
#print axioms WindowBridge.single_control
