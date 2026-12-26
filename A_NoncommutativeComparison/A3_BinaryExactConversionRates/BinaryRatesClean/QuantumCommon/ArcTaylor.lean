import QuantumCommon.ArcTaylorCore
import Mathlib.Analysis.Calculus.FDeriv.Star

/-! Two-variable expansion for a Hermitian path in terms of its axis derivatives. -/
noncomputable section
namespace QuantumCommon
open Filter Asymptotics Matrix QCert
open scoped Topology ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {f : ℝ × ℝ → Sq ι} {E G : Sq ι}

theorem arcTaylor_deriv_hermitian {p : ℝ × ℝ}
    (hh : ∀ᶠ x in 𝓝 p, (f x).IsHermitian) (v : ℝ × ℝ) :
    (fderiv ℝ f p v).IsHermitian := by
  have he : (fun x => star (f x)) =ᶠ[𝓝 p] f := hh
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_star] at hd
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] Sq ι => L v) hd

theorem arcTaylor_hessian_hermitian (hf : ContDiffAt ℝ 2 f 0)
    (hh : ∀ᶠ x in 𝓝 0, (f x).IsHermitian) (v w : ℝ × ℝ) :
    (fderiv ℝ (fderiv ℝ f) 0 v w).IsHermitian := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw : ∀ᶠ x in 𝓝 0, (fderiv ℝ f x w).IsHermitian :=
    hh.eventually_nhds.mono fun _ h => arcTaylor_deriv_hermitian h w
  have h := arcTaylor_deriv_hermitian (f := fun x => fderiv ℝ f x w) hw v
  rw [fderiv_clm_apply hd (differentiableAt_const w)] at h
  simpa using h

private theorem arcTaylor_axes (hf : ContDiffAt ℝ 2 f 0)
    (ha : HasDerivAt (fun s : ℝ => f (s,0)) E 0)
    (hb : HasDerivAt (fun u : ℝ => f (0,u)) G 0) :
    fderiv ℝ f 0 (1,0) = E ∧ fderiv ℝ f 0 (0,1) = G := by
  have h := (hf.differentiableAt two_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (s,(0 : ℝ))) (1,0) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun u : ℝ => ((0 : ℝ),u)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0:ℝ))
  exact ⟨(h.comp_hasDerivAt (f := fun s : ℝ => (s,(0:ℝ))) 0 h1).unique ha,
    (h.comp_hasDerivAt (f := fun u : ℝ => ((0:ℝ),u)) 0 h2).unique hb⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem arcTaylor_pair (x : ℝ × ℝ) :
    x = x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) := by
  ext <;> simp

omit [Fintype ι] [DecidableEq ι] in
private theorem arcTaylor_linear (L : ℝ × ℝ →L[ℝ] Sq ι) (x : ℝ × ℝ) :
    L x = x.1 • L (1,0) + x.2 • L (0,1) := by
  simpa only [map_add,map_smul] using congrArg L (arcTaylor_pair x)

omit [Fintype ι] [DecidableEq ι] in
private theorem arcTaylor_bilinear (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] Sq ι)
    (hs : ∀ v w, B v w = B w v) (x : ℝ × ℝ) :
    (1/2 : ℝ) • B x x = x.1^2 • ((1/2 : ℝ) • B (1,0) (1,0)) +
      (x.1*x.2) • B (1,0) (0,1) + x.2^2 • ((1/2 : ℝ) • B (0,1) (0,1)) := by
  have he := congrArg (fun y => (1/2 : ℝ) • B y y) (arcTaylor_pair x)
  refine he.trans ?_
  simp only [map_add,map_smul,add_apply,smul_apply,hs (0,1) (1,0)]
  module

omit [Fintype ι] [DecidableEq ι] in
private theorem arcTaylor_smul (x : ℝ) (M : Sq ι) : x • M = (x : ℂ) • M := by
  ext i j : 1
  simp [Complex.real_smul]

/-- The mixed coefficient is the mixed Fréchet derivative itself, whereas
the two pure coefficients each include a factor of one half. -/
theorem arcTaylor (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 1)
    (ha : HasDerivAt (fun s : ℝ => f (s,0)) E 0)
    (hb : HasDerivAt (fun u : ℝ => f (0,u)) G 0)
    (hh : ∀ᶠ x in 𝓝 0, (f x).IsHermitian) :
    ∃ S T U : Sq ι, S.IsHermitian ∧ T.IsHermitian ∧ U.IsHermitian ∧
      (fun x : ℝ × ℝ => f x - (1 + (x.1:ℂ) • E + (x.2:ℂ) • G +
        (x.1:ℂ)^2 • S + ((x.1:ℂ)*(x.2:ℂ)) • T + (x.2:ℂ)^2 • U)) =o[𝓝 0]
        (fun x => ‖x‖ ^ 2) := by
  let B := fderiv ℝ (fderiv ℝ f) 0
  have hs : ∀ v w, B v w = B w v := (hf.isSymmSndFDerivAt (by simp)).eq
  have hm : ∀ v w, (B v w).IsHermitian := arcTaylor_hessian_hermitian hf hh
  have hc (v : ℝ × ℝ) : ((1/2 : ℝ) • B v v).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,(hm v v).eq]
    simp
  obtain ⟨h1,h2⟩ := arcTaylor_axes hf ha hb
  refine ⟨(1/2 : ℝ) • B (1,0) (1,0),B (1,0) (0,1),(1/2 : ℝ) • B (0,1) (0,1),
    hc _,hm _ _,hc _,?_⟩
  refine (arcTaylor_peano hf).congr_left ?_
  intro x
  rw [h0,arcTaylor_linear (fderiv ℝ f 0),h1,h2,arcTaylor_bilinear B hs]
  simp only [arcTaylor_smul,Complex.ofReal_pow,Complex.ofReal_mul]
  abel

end QuantumCommon
