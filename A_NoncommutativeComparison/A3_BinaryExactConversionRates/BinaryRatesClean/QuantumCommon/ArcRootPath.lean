import QuantumCommon.ArcRootSmooth

/-! The two-parameter geometric mean used on the circle. Both axes
are exact real powers, including negative parameters. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {z : E} {p : E → ℝ}

private def arcRootDiagonal (I : Type) [DecidableEq I] : (I → ℂ) →ₗ[ℝ] Sq I where
  toFun := Matrix.diagonal
  map_add' d e := (Matrix.diagonal_add d e).symm
  map_smul' r d := Matrix.diagonal_smul r d

theorem arcRoot_fixed {A : Sq I} (ha : A.PosDef) (hp : ContDiffAt ℝ n p z) :
    ContDiffAt ℝ n (fun x => mpow A (p x)) z := by
  have hg : ContDiffAt ℝ n (fun x i => (ha.1.eigenvalues i ^ p x : ℝ) : E → I → ℝ) z := by
    apply contDiffAt_pi.mpr
    intro i
    simp only [Real.rpow_def_of_pos (ha.eigenvalues_pos i)]
    exact (contDiffAt_const.mul hp).exp
  have hd : ContDiffAt ℝ n (fun x => realDiag (fun i => ha.1.eigenvalues i ^ p x)) z := by
    have he : ContDiffAt ℝ n (fun x i => ((ha.1.eigenvalues i ^ p x : ℝ) : ℂ)) z :=
      contDiffAt_pi.mpr fun i => Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (contDiffAt_pi.mp hg i)
    exact (arcRootDiagonal I).toContinuousLinearMap.contDiff.contDiffAt.comp z he
  simp only [mpow_eq ha.1]
  exact (contDiffAt_const.mul hd).mul contDiffAt_const

variable {A B : Sq (Fin 2)}

theorem arcRoot_geom (ha : A.PosDef) (hb : B.PosDef)
    (hne : ¬ ∃ b : ℝ, B = (b:ℂ) • (1 : Sq (Fin 2))) :
    ContDiffAt ℝ n (fun x : ℝ × ℝ => weightedGeom (mpow A x.1) B x.2) 0 := by
  let M := fun x : ℝ × ℝ => mpow (mpow A x.1) (-1/2) * B * mpow (mpow A x.1) (-1/2)
  have hf (c : ℝ) : ContDiffAt ℝ n (fun x : ℝ × ℝ => mpow (mpow A x.1) c) 0 := by
    simp only [mpow_mpow ha]
    exact arcRoot_fixed ha (contDiffAt_fst.mul contDiffAt_const)
  have hm : ContDiffAt ℝ n M 0 :=
    ((hf (-1/2)).mul contDiffAt_const).mul (hf (-1/2))
  have hp (x : ℝ × ℝ) : (M x).PosDef := indexRelative_pos (mpow_posDef ha x.1) hb
  have hd : 0 < arcRootDisc (M 0) := by
    have he : M 0 = B := by
      simp only [M,mpow_mpow ha,Prod.fst_zero,zero_mul,frame_mpow_zero ha,
        Matrix.one_mul,Matrix.mul_one]
    rw [he]
    exact arcRoot_disc_pos hb (fun b e => hne ⟨b,e⟩)
  exact ((hf (1/2)).mul (arcRoot_spectral hm contDiffAt_snd hp hd)).mul (hf (1/2))

theorem arcRoot (ha : A.PosDef) (hb : B.PosDef)
    (hne : ¬ ∃ b : ℝ, B = (b:ℂ) • (1 : Sq (Fin 2))) :
    ∃ f : ℝ × ℝ → Sq (Fin 2), ContDiffAt ℝ 2 f 0 ∧
      (∀ s : ℝ, f (s,0) = mpow A s) ∧ (∀ s : ℝ, f (0,s) = mpow B s) ∧
      (∀ x, (f x).IsHermitian) ∧ (∀ x, HasMean (mpow A x.1) B x.2 (f x)) := by
  let f := fun x : ℝ × ℝ => weightedGeom (mpow A x.1) B x.2
  have hm (x : ℝ × ℝ) : HasMean (mpow A x.1) B x.2 (f x) :=
    hasMean_weightedGeom (mpow_posDef ha x.1) hb x.2
  refine ⟨f,arcRoot_geom ha hb hne,?_,?_,fun x => (indexMean_psd (hm x)).1,hm⟩
  · intro s
    have hr := mpow_posDef ha s
    change mpow (mpow A s) (1/2) * mpow (indexRelative (mpow A s) B) 0 *
      mpow (mpow A s) (1/2) = mpow A s
    rw [frame_mpow_zero (indexRelative_pos hr hb),Matrix.mul_one,(mean_sqrt_products hr).1]
  · intro s
    have h : HasMean (mpow A 0) B s (f (0,s)) := hm (0,s)
    rw [frame_mpow_zero ha] at h
    exact hasMean_unique h (hasMean_from_one hb s)

end QuantumCommon
