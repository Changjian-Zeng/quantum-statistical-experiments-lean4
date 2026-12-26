import QuantumCommon.ArcTaylorGeneralSpectrum

/-! Smoothness of variable powers of positive definite matrices in finite
dimensions. Spectral multiplicities may change along the path. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Filter FormalMultilinearSeries
open scoped Topology ComplexOrder Matrix.Norms.L2Operator
variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E} {M : E → Sq I} {t : E → ℝ}

/-- Use one scaling constant throughout a neighborhood of the base point. -/
theorem arcTaylor_mlog (hM : ContDiffAt ℝ n M x)
    (hp : ∀ᶠ y in 𝓝 x, (M y).PosDef) :
    ContDiffAt ℝ n (fun y => mlog (M y)) x := by
  obtain ⟨c,hc,he⟩ := arcTaylor_shrink hp.self_of_nhds
  let D := fun y => (1 : Sq I) - (c : ℂ) • M y
  have hd : ContDiffAt ℝ n D x := contDiffAt_const.sub (hM.const_smul (c : ℂ))
  have hr : ∀ᶠ y in 𝓝 x, ‖D y‖ < 1 :=
    hd.continuousAt.norm.eventually (gt_mem_nhds he)
  have hs : ContDiffAt ℝ n
      (fun y => ofScalarsSum arcTaylor_weights (D y) - (Real.log c : ℂ) • (1 : Sq I)) x :=
    ((arcTaylor_analytic (x := D x) he).contDiffAt.comp x hd).sub contDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hp,hr] with y hy h
  rw [show D y = 1 - (c : ℂ) • M y from rfl,
    arcTaylor_matrix_log (scale_posDef hy hc) h,mlog_scale hy hc,add_sub_cancel_left]

theorem arcTaylor_mpow (hM : ContDiffAt ℝ n M x) (ht : ContDiffAt ℝ n t x)
    (hp : ∀ᶠ y in 𝓝 x, (M y).PosDef) :
    ContDiffAt ℝ n (fun y => mpow (M y) (t y)) x := by
  have hs : ContDiffAt ℝ n (fun y => t y • mlog (M y)) x :=
    ht.smul (arcTaylor_mlog hM hp)
  have he := (NormedSpace.exp_analytic (𝕂 := ℝ)
    (t x • mlog (M x))).contDiffAt (n := n)
  apply (he.comp x hs).congr_of_eventuallyEq
  filter_upwards [hp] with y hy
  exact (arcTaylor_exp_log hy (t y)).symm

theorem arcTaylor_geom {N : E → Sq I} (hM : ContDiffAt ℝ n M x)
    (hN : ContDiffAt ℝ n N x) (ht : ContDiffAt ℝ n t x)
    (hp : ∀ᶠ y in 𝓝 x, (M y).PosDef) (hq : ∀ᶠ y in 𝓝 x, (N y).PosDef) :
    ContDiffAt ℝ n (fun y => weightedGeom (M y) (N y) (t y)) x := by
  have hu := arcTaylor_mpow (t := fun _ => 1/2) hM contDiffAt_const hp
  have hv := arcTaylor_mpow (t := fun _ => -1/2) hM contDiffAt_const hp
  have hr : ContDiffAt ℝ n (fun y => indexRelative (M y) (N y)) x := (hv.mul hN).mul hv
  have hd : ∀ᶠ y in 𝓝 x, (indexRelative (M y) (N y)).PosDef :=
    (hp.and hq).mono fun _ h => indexRelative_pos h.1 h.2
  exact (hu.mul (arcTaylor_mpow hr ht hd)).mul hu

variable {A B : Sq I}

theorem arcTaylor_path (ha : A.PosDef) (hb : B.PosDef) :
    ∃ f : ℝ × ℝ → Sq I, ContDiffAt ℝ 2 f 0 ∧
      (∀ s : ℝ, f (s,0) = mpow A s) ∧ (∀ s : ℝ, f (0,s) = mpow B s) ∧
      (∀ x, (f x).IsHermitian) ∧ (∀ x, HasMean (mpow A x.1) B x.2 (f x)) := by
  let f := fun x : ℝ × ℝ => weightedGeom (mpow A x.1) B x.2
  have hm (x : ℝ × ℝ) : HasMean (mpow A x.1) B x.2 (f x) :=
    hasMean_weightedGeom (mpow_posDef ha x.1) hb x.2
  have hs : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => mpow A x.1) 0 :=
    arcTaylor_mpow contDiffAt_const contDiffAt_fst (Eventually.of_forall fun _ => ha)
  have h : ContDiffAt ℝ 2 f 0 :=
    arcTaylor_geom hs contDiffAt_const contDiffAt_snd
      (Eventually.of_forall fun x => mpow_posDef ha x.1) (Eventually.of_forall fun _ => hb)
  refine ⟨f,h,?_,?_,fun x => (indexMean_psd (hm x)).1,hm⟩
  · intro s
    have hr := mpow_posDef ha s
    change mpow (mpow A s) (1/2) * mpow (indexRelative (mpow A s) B) 0 *
      mpow (mpow A s) (1/2) = mpow A s
    rw [frame_mpow_zero (indexRelative_pos hr hb),Matrix.mul_one,(mean_sqrt_products hr).1]
  · intro s
    have he : HasMean (mpow A 0) B s (f (0,s)) := hm (0,s)
    rw [frame_mpow_zero ha] at he
    exact hasMean_unique he (hasMean_from_one hb s)

end QuantumCommon
