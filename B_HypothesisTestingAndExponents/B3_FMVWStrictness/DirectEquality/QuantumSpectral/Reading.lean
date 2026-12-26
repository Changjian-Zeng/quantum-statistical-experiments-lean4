import QuantumSpectral

noncomputable section
namespace MatrixTest
open Matrix QuantumSpectral ZeroInterDuality Set MeasureTheory Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {m : ℕ} {S T : Set (Space m)}

def success (S T : Set (Space m)) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ W : Space (m^n), W.PosSemidef ∧ (1-W).PosSemidef ∧
    (∀ X ∈ S, p ≤ (matTensorPow X n * W).trace.re) ∧
    (∀ Y ∈ T, (matTensorPow Y n * W).trace.re ≤ Real.exp (-(n:ℝ)*r))}

def radii (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  let H := {Y : Space m | Y.PosSemidef ∧ Y.trace = 1} ∪ (fun Y => Real.exp r • Y) '' T
  let _ : MeasurableSpace ↥H := borel _
  {t : ℝ | 0 < t ∧ ∃ X ∈ S, ∃ μ : ProbabilityMeasure ↥H, ∀ n : ℕ,
    matTensorPow (t • X) n ≤ ∫ Y, matTensorPow Y.val n ∂(μ : Measure ↥H)}

theorem readout_equivalence (hs : StateFamily S) (ht : Positive.PositiveFamily T) (n : ℕ) (r : ℝ) :
    success S T n r = bestSuccess S T n r := by
  unfold success bestSuccess
  congr 1
  ext p
  constructor
  · rintro ⟨W,hW,hw,lo,hi⟩
    exact ⟨fun Z => expectation (matTensorPow Z n) W,
      ⟨W,⟨hW,hw⟩,fun _ _ => rfl⟩,lo,hi⟩
  · rintro ⟨f,⟨W,hW,e⟩,lo,hi⟩
    exact ⟨W,hW.1,hW.2,fun Z hz => (lo Z hz).trans_eq (e Z (hs.2 Z hz).1),
      fun Z hz => (e Z (ht.pos Z hz)).symm.trans_le (hi Z hz)⟩

/-- Same binary effect for all labels. Same probability witness for all lengths. -/
theorem exact_limit (ns : S.Nonempty)
    (ps : ∀ X ∈ S, X.PosSemidef ∧ X.trace = 1)
    (pt : ∀ Y ∈ T, Y.PosSemidef)
    (cs : IsCompact S) (ct : IsCompact T) (r : ℝ) :
    IsGreatest (radii S T r) (sSup (radii S T r)) ∧
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 r) →
      Tendsto (fun n : ℕ => -Real.log (success S T n (u n)) / n) atTop
        (𝓝 (Real.log (sSup (radii S T r)))) := by
  have hs : StateFamily S := ⟨ns,ps⟩
  have ht : Positive.PositiveFamily T := ⟨pt,ct⟩
  have h := Positive.greatest_scale hs ht cs r
  constructor
  · change IsGreatest (admissibleScales S T r) (sSup (admissibleScales S T r))
    rwa [h.csSup_eq]
  · intro u hu
    simp only [readout_equivalence hs ht]
    exact (Positive.strong_formula hs ht cs r).2.2 u hu

def gauges (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  let H := {Y : Space m | Y.PosSemidef ∧ Y.trace = 1} ∪ (fun Y => Real.exp r • Y) '' T
  {u | 0 < u ∧ ∃ X : Space m, X*Xᴴ ∈ S ∧
    ∀ p : Space m → ℂ, Poly p → ∀ b : ℝ,
      (∀ Z : Space m, (∃ A ∈ H, Z*Zᴴ ≤ A) → ‖p Z‖ ≤ b) → ‖p (u⁻¹ • X)‖ ≤ b}

def values (S T : Set (Space m)) (n : ℕ) (r : ℝ) : Set ℝ :=
  let H := {Y : Space m | Y.PosSemidef ∧ Y.trace = 1} ∪ (fun Y => Real.exp r • Y) '' T
  {q | ∀ X : Space m, X*Xᴴ ∈ S → ∃ p : Space m → ℂ, Homogeneous n p ∧
    (∀ Z : Space m, (∃ A ∈ H, Z*Zᴴ ≤ A) → ‖p Z‖ ≤ 1) ∧ q ≤ ‖p X‖^2}

theorem joint (ns : S.Nonempty)
    (ps : ∀ X ∈ S, X.PosSemidef ∧ X.trace = 1)
    (pt : ∀ Y ∈ T, Y.PosSemidef)
    (cs : IsCompact S) (ct : IsCompact T) (r : ℝ) :
    IsLeast (gauges S T r) (sInf (gauges S T r)) ∧
    IsGreatest (radii S T r) (sSup (radii S T r)) ∧
    -2 * Real.log (sInf (gauges S T r)) = Real.log (sSup (radii S T r)) ∧
    (∀ n : ℕ, 0 < n →
      let D : ℝ := Nat.multichoose (m^2) n
      let v := sSup (values S T n r)
      IsGreatest (values S T n r) v ∧ success S T n r ≤ v ∧
      v ≤ D^3 * success S T n r ∧
      success S T n r ≤ Real.exp (-(n:ℝ) * Real.log (sSup (radii S T r)))) ∧
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 r) →
      Tendsto (fun n : ℕ => -Real.log (success S T n (u n)) / n) atTop
        (𝓝 (Real.log (sSup (radii S T r)))) ∧
      Tendsto (fun n : ℕ => -Real.log (sSup (values S T n (u n))) / n) atTop
        (𝓝 (Real.log (sSup (radii S T r)))) := by
  have hs : StateFamily S := ⟨ns,ps⟩
  have ht : Positive.PositiveFamily T := ⟨pt,ct⟩
  have k := Positive.least_dilation hs ht cs r
  have h := exact_limit ns ps pt cs ct r
  have e : strongRate S T r = Real.log (sSup (radii S T r)) :=
    (Positive.strong_formula hs ht cs r).2.1
  refine ⟨?_,h.1,(Positive.gram_formula hs ht cs r).2.1.symm.trans e,?_,
    fun u hu => ⟨h.2 u hu,?_⟩⟩
  · change IsLeast (Positive.dilations S T r) (sInf (Positive.dilations S T r))
    rwa [k.csInf_eq]
  · intro n hn
    rw [readout_equivalence hs ht]
    have b := Positive.cubic_block hs ht hn r
    refine ⟨(Positive.poly_minmax hs cs T hn r).2.2,b.1.trans b.2.2.1,b.2.2.2.2,?_⟩
    rw [← e]
    exact (Real.log_le_iff_le_exp (Positive.best_bounds hs ht n r).1).mp (by
      have q := (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp
        (Positive.rate_block hs ht hn r)
      linarith)
  · rw [← e]
    exact Positive.poly_limit hs ht hu

end MatrixTest

#print axioms MatrixTest.success
#print axioms MatrixTest.radii
#print axioms MatrixTest.readout_equivalence
#print axioms MatrixTest.exact_limit

#print axioms MatrixTest.gauges
#print axioms MatrixTest.values
#print axioms MatrixTest.joint

-- Additional observations

/-! Compact matrix balls and the equality case of trace monotonicity. -/
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ}

theorem compact_grams {H : Set (Space m)} (cH : IsCompact H)
    (pH : ∀ A ∈ H, A.PosSemidef) : IsCompact (gramSet H) := by
  have cr : IsCompact (CFC.sqrt '' H) :=
    cH.image_of_continuousOn (CFC.continuousOn_sqrt.mono fun A hA => (pH A hA).nonneg)
  let B := Metric.closedBall (0 : Space m) 1
  let f (p : Space m × Space m) := p.1 * p.2
  have eq : gramSet H = f '' ((CFC.sqrt '' H) ×ˢ B) := by
    rw [gram_balls pH]
    ext X
    constructor
    · rintro ⟨A,hA,C,hC,rfl⟩
      exact ⟨(CFC.sqrt A,C),⟨⟨A,hA,rfl⟩,by simpa [B,Metric.mem_closedBall] using hC⟩,rfl⟩
    · rintro ⟨⟨R,C⟩,⟨⟨A,hA,hr⟩,hC⟩,rfl⟩
      change CFC.sqrt A = R at hr
      exact ⟨A,hA,C,by simpa [B,Metric.mem_closedBall] using hC,
        congrArg (fun Y : Space m => Y * C) hr.symm⟩
  rw [eq]
  exact (cr.prod (isCompact_closedBall _ _)).image (continuous_fst.mul continuous_snd)

theorem gram_eq_of_trace {A B : Space m} (h : A ≤ B)
    (e : B.trace.re ≤ A.trace.re) : A = B := by
  have hp := Matrix.le_iff.mp h
  have hn := Complex.nonneg_iff.mp hp.trace_nonneg
  have he : (B - A).trace.re ≤ 0 := by
    rw [trace_sub, Complex.sub_re]
    exact sub_nonpos.mpr e
  exact (sub_eq_zero.mp (hp.trace_eq_zero_iff.mp
    (Complex.ext (le_antisymm he hn.1) hn.2.symm))).symm

end QuantumSpectral

/-! Polynomial separation at a boundary point of the matrix ball. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

private theorem peak_real {z : ℂ} (hz : ‖z‖ ≤ 1) (hp : 2 ≤ ‖1 + z‖) : 1 ≤ z.re := by
  have u := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have v := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 2
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add] at u v
  nlinarith only [u, v]

/-- The affine term fixes the phase of the maximizing matrix. -/
theorem sphere_peak {m : ℕ} {H : Set (Space m)} {X : Space m}
    (cH : IsCompact H) (nH : H.Nonempty) (pH : ∀ A ∈ H, sq A ≤ 1)
    (hx : sq X = 1) (hh : X ∈ hull H) : X ∈ H := by
  let p (A : Space m) := 1 + (Xᴴ * A).trace
  have hp : Poly p := by
    apply (Poly.const 1).add
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    apply poly_sum
    intro i
    apply poly_sum
    intro j
    exact (Poly.const _).mul (Poly.entry j i)
  obtain ⟨Y,hy,hmax⟩ := cH.exists_isMaxOn nH hp.cont.norm.continuousOn
  have h : 2 ≤ ‖p Y‖ := by
    have he : (p X).re = 2 := by
      rw [show p X = 1 + (Xᴴ * X).trace from rfl, Complex.add_re, Complex.one_re,
        show (Xᴴ * X).trace.re = 1 from hx, one_add_one_eq_two]
    exact he.symm.le.trans ((Complex.re_le_norm _).trans (hh p hp _ (fun _ hA => hmax hA)))
  have bound : ‖(Xᴴ * Y).trace‖ ≤ 1 := by
    apply (sq_cauchy X Y).trans
    simpa only [hx, Real.sqrt_one, one_mul] using
      (show Real.sqrt (sq X) * Real.sqrt (sq Y) ≤ Real.sqrt (sq X) * Real.sqrt 1 from
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pH Y hy)) (Real.sqrt_nonneg _))
  have hr := peak_real bound h
  have sym : (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re := by
    rw [← Complex.conj_re (Xᴴ * Y).trace, ← Complex.star_def, ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  have zero : sq (X-Y) = 0 := by
    refine le_antisymm ?_ (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg).1
    have hy' := pH Y hy
    unfold sq at hx hy' ⊢
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re, sym]
    linarith only [hx, hy', hr]
  exact (sub_eq_zero.mp (eq_zero_of_sq _ zero)).symm ▸ hy

end QuantumSpectral

/-! A one-sided comparison of strong rates can be tested on the source family. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T : Set (Space m)}

private theorem reduce_trial {n : ℕ} {f : Space m → ℝ} (hf : Trial m n f)
    {X Y : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef) {u a : ℝ}
    (h : f (Real.exp u • X) ≤ f Y) :
    f (Real.exp (u - a) • X) ≤ f (Real.exp (-a) • Y) := by
  rw [hf.exp_scale hx] at h
  rw [hf.exp_scale hx, hf.exp_scale hy, sub_eq_add_neg, mul_add, Real.exp_add,
    mul_comm (Real.exp ((n : ℝ) * u)), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem compare_on_source_all (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∀ X ∈ flatStates m, strongRate {X} S r ≤ strongRate {X} T r + a) ↔
      ∀ X ∈ S, r ≤ strongRate {X} T r + a := by
  constructor
  · intro h X hx
    have mem : X ∈ flatStates m := hs.2 X hx
    apply le_trans _ (h X mem)
    apply (strong_power mem hs cs r r).1.mpr
    exact fun _ _ _ => ⟨⟨_, Or.inr ⟨X, hx, rfl⟩⟩, le_rfl⟩
  intro h X hx
  apply sub_le_iff_le_add.mp
  apply (strong_power hx ht ct r _).1.mpr
  intro n f hf
  obtain ⟨Y, hy⟩ := (strong_power hx hs cs r (strongRate {X} S r)).1.mp le_rfl n f hf
  have b := reduce_trial (a := a) hf hx.1 (augmented_pos hs r Y) hy
  obtain ⟨Y, hY⟩ := Y
  change f (Real.exp (strongRate {X} S r - a) • X) ≤ f (Real.exp (-a) • Y) at b
  rcases hY with hY | ⟨Z, hz, rfl⟩
  · refine ⟨⟨Y, Or.inl hY⟩, b.trans ?_⟩
    rw [hf.exp_scale hY.1]
    exact mul_le_of_le_one_left (hf.nonneg hY.1) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr ha)))
  have hz' : Z ∈ flatStates m := hs.2 Z hz
  obtain ⟨W, hw⟩ := (strong_power hz' ht ct r (r - a)).1.mp
    (sub_le_iff_le_add.mpr (h Z hz)) n f hf
  rw [smul_smul, ← Real.exp_add, add_comm (-a), ← sub_eq_add_neg] at b
  exact ⟨W, b.trans hw⟩

theorem compare_on_source (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) {r a : ℝ} (_hr : 0 ≤ r) (ha : 0 ≤ a) :
    (∀ X ∈ flatStates m, strongRate {X} S r ≤ strongRate {X} T r + a) ↔
      ∀ X ∈ S, r ≤ strongRate {X} T r + a :=
  compare_on_source_all hs ht cs ct r ha

end QuantumSpectral

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {S T : Set (Space m)} {r : ℝ} {X : Space m}

private theorem read_ceiling {Y A : Space m} (h : Y*Yᴴ ≤ A) :
    sq Y ≤ A.trace.re := by
  have l := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rw [Matrix.trace_sub,Complex.sub_re] at l
  rw [sq,Matrix.trace_mul_comm]
  exact sub_nonneg.mp l

theorem readback_level (ht : StateFamily T) (ct : IsCompact T)
    (hr : 0 < r) (hx : X ∈ flatStates m) :
    strongRate {X} T r = r ↔ X ∈ T := by
  have hs : StateFamily ({X} : Set (Space m)) :=
    ⟨singleton_nonempty _,by rintro _ rfl; exact hx⟩
  have l := rate_upper hs ht r
  rw [max_eq_right hr.le] at l
  have e := (strong_power hx ht ct r r).1
  constructor
  · intro he
    let H := augmentedTests T r
    let F := (fun B : Space m => Real.exp (-r) • B) '' H
    have cf : IsCompact F := (augmented_compact ht ct r).image
      (continuous_id.const_smul (Real.exp (-r)))
    have nf : F.Nonempty := ⟨_,X,Or.inl hx,rfl⟩
    have pf : ∀ A ∈ F, A.PosSemidef := by
      rintro _ ⟨B,hb,rfl⟩
      exact (augmented_pos ht r ⟨B,hb⟩).smul (Real.exp_pos _).le
    have tr : ∀ A ∈ F, A.trace.re ≤ 1 ∧ (A.trace.re = 1 → A ∈ T) := by
      rintro _ ⟨B,hb,rfl⟩
      rcases hb with h|⟨Y,hy,rfl⟩
      · have t : (Real.exp (-r) • B).trace.re < 1 := by
          rw [trace_smul,h.2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
        exact ⟨t.le,fun h' => False.elim (t.ne h')⟩
      · change (Real.exp (-r) • (Real.exp r • Y)).trace.re ≤ 1 ∧
          ((Real.exp (-r) • (Real.exp r • Y)).trace.re = 1 →
            Real.exp (-r) • (Real.exp r • Y) ∈ T)
        rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,
          (ht.2 Y hy).2,Complex.one_re]
        exact ⟨le_rfl,fun _ => hy⟩
    have test : TrialMax (fun Y : ↥F => Y.val) X := by
      intro n f hf
      obtain ⟨B,hB⟩ := e.mp he.ge n f hf
      refine ⟨⟨_,B.val,B.property,rfl⟩,?_⟩
      change f X ≤ f (Real.exp (-r) • B.val)
      rw [hf.exp_scale hx.1] at hB
      rw [hf.exp_scale (augmented_pos ht r B),mul_neg,Real.exp_neg]
      exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hB
    obtain ⟨Y,hY⟩ := gram_root hx.1
    have hy : sq Y = 1 := by rw [sq,Matrix.trace_mul_comm,hY,hx.2,Complex.one_re]
    have nu : (gramSet F).Nonempty := by
      obtain ⟨Z,hz⟩ := nf
      exact ⟨0,Z,hz,by simpa using (pf Z hz).nonneg⟩
    have bu : ∀ A ∈ gramSet F, sq A ≤ 1 := by
      rintro _ ⟨Z,hz,le⟩
      exact (read_ceiling le).trans (tr _ hz).1
    have py := (gram_hull (X := Y) nf cf pf).mpr (by rw [hY]; exact test)
    obtain ⟨Z,hz,le⟩ := sphere_peak (compact_grams cf pf) nu bu hy py
    rw [hY] at le
    have t := tr _ hz
    have g : X = Z := gram_eq_of_trace le (by rw [hx.2,Complex.one_re]; exact t.1)
    exact g.symm ▸ t.2 (by rw [← g,hx.2,Complex.one_re])
  · intro h
    exact le_antisymm l (e.mpr fun _ _ _ => ⟨⟨_,Or.inr ⟨X,h,rfl⟩⟩,le_rfl⟩)

theorem readback_order (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (hr : 0 < r) :
    (∀ X ∈ flatStates m, strongRate {X} S r ≤ strongRate {X} T r) ↔ S ⊆ T := by
  have h := compare_on_source hs ht cs ct hr.le (le_refl (0:ℝ))
  simp only [add_zero] at h
  rw [h]
  constructor
  · intro k X hx
    have s : StateFamily ({X} : Set (Space m)) := hs.single hx
    have u := rate_upper s ht r
    rw [max_eq_right hr.le] at u
    exact (readback_level ht ct hr (hs.2 X hx)).mp (le_antisymm u (k X hx))
  · intro h X hx
    exact ((readback_level ht ct hr (hs.2 X hx)).mpr (h hx)).ge

end QuantumSpectral

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {S T : Set (Space m)} {r a : ℝ}

/-- Positive matrices dominated in every tensor test by the augmented family. -/
def tensorRegion (S : Set (Space m)) (r : ℝ) : Set (Space m) :=
  {A | A.PosSemidef ∧ TrialMax (fun Y : ↥(augmentedTests S r) => Y.val) A}

def inclusionScales (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {u | 1 ≤ u ∧ ∀ A ∈ tensorRegion S r, u⁻¹ • A ∈ tensorRegion T r}

theorem inclusion_test (hs : StateFamily S) (ht : StateFamily T)
    (ct : IsCompact T) (r : ℝ) (ha : 0 ≤ a) :
    Real.exp a ∈ inclusionScales S T r ↔ ∀ X ∈ S, r ≤ strongRate {X} T r + a := by
  constructor
  · rintro ⟨_,h⟩ X hx
    have hX : X ∈ flatStates m := hs.2 X hx
    have hz : Real.exp r • X ∈ tensorRegion S r :=
      ⟨hX.1.smul (Real.exp_pos _).le,fun _ _ _ => ⟨⟨_,Or.inr ⟨X,hx,rfl⟩⟩,le_rfl⟩⟩
    have z := (h _ hz).2
    rw [smul_smul,← Real.exp_neg,← Real.exp_add,add_comm (-a),← sub_eq_add_neg] at z
    exact sub_le_iff_le_add.mp ((strong_power hX ht ct r (r-a)).1.mpr z)
  · intro h
    refine ⟨Real.one_le_exp_iff.mpr ha,?_⟩
    rintro A ⟨hp,hA⟩
    rw [← Real.exp_neg]
    refine ⟨hp.smul (Real.exp_pos _).le,?_⟩
    intro n f hf
    obtain ⟨Y,hy⟩ := hA n f hf
    have b : f (Real.exp (-a) • A) ≤ f (Real.exp (-a) • Y.val) := by
      rw [hf.exp_scale hp,hf.exp_scale (augmented_pos hs r Y)]
      exact mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
    obtain ⟨Y,hY⟩ := Y
    change f (Real.exp (-a) • A) ≤ f (Real.exp (-a) • Y) at b
    rcases hY with hY | ⟨Z,hz,rfl⟩
    · refine ⟨⟨Y,Or.inl hY⟩,b.trans ?_⟩
      rw [hf.exp_scale hY.1]
      exact mul_le_of_le_one_left (hf.nonneg hY.1) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr ha)))
    obtain ⟨W,hw⟩ := (strong_power (X := Z) (hs.2 Z hz) ht ct r (r-a)).1.mp
      (sub_le_iff_le_add.mpr (h Z hz)) n f hf
    rw [smul_smul,← Real.exp_add,add_comm (-a),← sub_eq_add_neg] at b
    exact ⟨W,b.trans hw⟩

def rateDifferences (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  (fun X => strongRate {X} S r - strongRate {X} T r) '' flatStates m

def sourceDifferences (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  (fun X => r - strongRate {X} T r) '' S

theorem readback_gap (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (hr : 0 ≤ r) :
    let d := sSup (sourceDifferences S T r)
    IsLUB (sourceDifferences S T r) d ∧ IsLUB (rateDifferences S T r) d ∧
    IsLeast (inclusionScales S T r) (Real.exp d) ∧
    sSup (rateDifferences S T r) = Real.log (sInf (inclusionScales S T r)) := by
  let d := sSup (sourceDifferences S T r)
  have ne : (sourceDifferences S T r).Nonempty := hs.1.image _
  have ub : BddAbove (sourceDifferences S T r) := by
    refine ⟨r,?_⟩
    rintro _ ⟨X,hx,rfl⟩
    exact sub_le_self _ (rate_nonneg (hs.single hx) ht r)
  have l : IsLUB (sourceDifferences S T r) d := isLUB_csSup ne ub
  have sn (X) (hx : X ∈ S) : r ≤ strongRate {X} T r + d := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (l.1 ⟨X,hx,rfl⟩)
  have nn : 0 ≤ d := by
    obtain ⟨X,hx⟩ := hs.1
    have k := rate_upper (hs.single hx) ht r
    rw [max_eq_right hr] at k
    exact (sub_nonneg.mpr k).trans (l.1 ⟨X,hx,rfl⟩)
  have sub : sourceDifferences S T r ⊆ rateDifferences S T r := by
    rintro _ ⟨X,hx,rfl⟩
    have x : X ∈ flatStates m := hs.2 X hx
    have lo := (strong_power x hs cs r r).1.mpr
      (fun _ _ _ => ⟨⟨_,Or.inr ⟨X,hx,rfl⟩⟩,le_rfl⟩)
    have hi := rate_upper (hs.single hx) hs r
    rw [max_eq_right hr] at hi
    exact ⟨X,x,congrArg (fun y : ℝ => y - strongRate {X} T r) (le_antisymm hi lo)⟩
  have all : IsLUB (rateDifferences S T r) d := by
    refine ⟨?_,fun u hu => l.2 (fun _ h => hu (sub h))⟩
    rintro _ ⟨X,hx,rfl⟩
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact (compare_on_source hs ht cs ct hr nn).mpr sn X hx
  have fac : IsLeast (inclusionScales S T r) (Real.exp d) := by
    refine ⟨(inclusion_test hs ht ct r nn).mpr sn,?_⟩
    intro u hu
    have pu : 0 < u := zero_lt_one.trans_le hu.1
    have t := (inclusion_test hs ht ct r (Real.log_nonneg hu.1)).mp (by rwa [Real.exp_log pu])
    apply (Real.le_log_iff_exp_le pu).mp
    apply l.2
    rintro _ ⟨X,hx,rfl⟩
    exact sub_le_iff_le_add.mpr ((t X hx).trans_eq (add_comm _ _))
  refine ⟨l,all,fac,?_⟩
  rw [all.csSup_eq (ne.mono sub),fac.csInf_eq,Real.log_exp]

end QuantumSpectral

#print axioms QuantumSpectral.compact_grams
#print axioms QuantumSpectral.gram_eq_of_trace
#print axioms QuantumSpectral.sphere_peak
#print axioms QuantumSpectral.compare_on_source_all
#print axioms QuantumSpectral.compare_on_source
#print axioms QuantumSpectral.readback_level
#print axioms QuantumSpectral.readback_order
#print axioms QuantumSpectral.tensorRegion
#print axioms QuantumSpectral.inclusionScales
#print axioms QuantumSpectral.inclusion_test
#print axioms QuantumSpectral.rateDifferences
#print axioms QuantumSpectral.sourceDifferences
#print axioms QuantumSpectral.readback_gap
