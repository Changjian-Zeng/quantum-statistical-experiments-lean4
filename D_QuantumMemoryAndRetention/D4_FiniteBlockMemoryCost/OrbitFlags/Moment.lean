import Renyi
import Chord

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix Unitary Real
open scoped ComplexOrder
namespace QCert

theorem pair_cosh {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (he : d^2 = x*y) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ t : ℝ, x^t + y^t = 2*d^t*cosh (t*u) := by
  let a := log x - log d
  have hl : log d + log d = log x + log y := by
    rw [← log_mul hd.ne' hd.ne',← sq,he,log_mul hx.ne' hy.ne']
  refine ⟨|a|,abs_nonneg _,fun t => ?_⟩
  have hu : cosh (t*|a|) = cosh (t*a) := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,cosh_neg]
  have hy' : log y = log d-a := by unfold a; linarith only [hl]
  have hx' : log x = log d+a := by unfold a; ring
  rw [hu,cosh_eq,rpow_def_of_pos hx,rpow_def_of_pos hy,rpow_def_of_pos hd,hx',hy',
    show (log d+a)*t = log d*t + t*a by ring,
    show (log d-a)*t = log d*t + -(t*a) by ring,exp_add,exp_add]
  ring

variable {A B C : Sq (Fin 2)} {h t d : ℝ}

theorem det_two (ha : A.PosDef) :
    A.det.re = ha.1.eigenvalues 0 * ha.1.eigenvalues 1 := by
  rw [ha.1.det_eq_prod_eigenvalues,Fin.prod_univ_two]
  simp

theorem trace_two (ha : A.PosDef) (t : ℝ) :
    (mpow A t).trace.re = ha.1.eigenvalues 0 ^ t + ha.1.eigenvalues 1 ^ t := by
  have hu : (ha.1.eigenvectorUnitary : Sq (Fin 2))ᴴ *
      (ha.1.eigenvectorUnitary : Sq (Fin 2)) = 1 :=
    coe_star_mul_self ha.1.eigenvectorUnitary
  rw [mpow_eq ha.1,trace_mul_cycle,hu,Matrix.one_mul]
  simp [realDiag,trace,Fin.sum_univ_two]

theorem moment_angle (ha : A.PosDef) (hd : 0 < d) (he : d^2 = A.det.re) :
    ∃ u : ℝ, 0 ≤ u ∧ A.trace.re = 2*d*cosh u ∧
      ∀ t : ℝ, (mpow A t).trace.re = 2*d^t*cosh (t*u) := by
  obtain ⟨u,hu,hp⟩ := pair_cosh (ha.eigenvalues_pos 0) (ha.eigenvalues_pos 1) hd
    (he.trans (det_two ha))
  refine ⟨u,hu,?_,fun t => (trace_two ha t).trans (hp t)⟩
  rw [ha.1.trace_eq_sum_eigenvalues,Fin.sum_univ_two]
  simpa using hp 1

theorem det_scale (ha : A.PosDef) : ∃ d : ℝ, 0 < d ∧ d^2 = A.det.re := by
  have hp : 0 < A.det.re := by
    rw [det_two ha]
    exact mul_pos (ha.eigenvalues_pos _) (ha.eigenvalues_pos _)
  exact ⟨√A.det.re,Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le⟩

theorem chord_cancel {u v w : ℝ} (hd : 0 < d)
    (he : A.trace = (1-(h:ℂ))*B.trace + (h:ℂ)*C.trace)
    (hu : A.trace.re = 2*d*cosh u) (hv : B.trace.re = 2*d*cosh v)
    (hw : C.trace.re = 2*d*cosh w) :
    cosh u = (1-h)*cosh v+h*cosh w := by
  have hr := congrArg Complex.re he
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.sub_im,Complex.one_im,Complex.ofReal_im,zero_mul,
    sub_zero,hu,hv,hw] at hr
  apply mul_left_cancel₀ (show 2*d ≠ 0 by positivity)
  linarith only [hr]

theorem moment_high (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef)
    (hab : A.det = B.det) (hcb : C.det = B.det)
    (he : A.trace = (1-(h:ℂ))*B.trace + (h:ℂ)*C.trace)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (ht : 1 < t) :
    (mpow A t).trace.re ≤ (1-h)*(mpow B t).trace.re + h*(mpow C t).trace.re := by
  obtain ⟨d,hd,heq⟩ := det_scale hb
  obtain ⟨u,hu,hu1,hut⟩ := moment_angle ha hd (by rwa [hab])
  obtain ⟨v,hv,hv1,hvt⟩ := moment_angle hb hd heq
  obtain ⟨w,hw,hw1,hwt⟩ := moment_angle hc hd (by rwa [hcb])
  have q := QRate.chord_high hu hv hw hh h1 ht (chord_cancel hd he hu1 hv1 hw1)
  rw [hut,hvt,hwt]
  linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*d^t)]

theorem moment_low (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef)
    (hab : A.det = B.det) (hcb : C.det = B.det)
    (he : A.trace = (1-(h:ℂ))*B.trace + (h:ℂ)*C.trace)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    (1-h)*(mpow B t).trace.re + h*(mpow C t).trace.re ≤ (mpow A t).trace.re := by
  obtain ⟨d,hd,heq⟩ := det_scale hb
  obtain ⟨u,hu,hu1,hut⟩ := moment_angle ha hd (by rwa [hab])
  obtain ⟨v,hv,hv1,hvt⟩ := moment_angle hb hd heq
  obtain ⟨w,hw,hw1,hwt⟩ := moment_angle hc hd (by rwa [hcb])
  have q := QRate.chord_low hu hv hw hh h1 ht ht' (chord_cancel hd he hu1 hv1 hw1)
  rw [hut,hvt,hwt]
  linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*d^t)]

theorem moment_mono (ha : A.PosDef) (hb : B.PosDef) (hab : A.det = B.det)
    (he : A.trace.re ≤ B.trace.re) (ht : 0 < t) :
    (mpow A t).trace.re ≤ (mpow B t).trace.re := by
  obtain ⟨d,hd,heq⟩ := det_scale hb
  obtain ⟨u,hu,hu1,hut⟩ := moment_angle ha hd (by rwa [hab])
  obtain ⟨v,hv,hv1,hvt⟩ := moment_angle hb hd heq
  rw [hu1,hv1,mul_le_mul_iff_right₀ (by positivity : 0 < 2*d),cosh_le_cosh] at he
  rw [hut,hvt,mul_le_mul_iff_right₀ (by positivity : 0 < 2*d^t),cosh_le_cosh,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_pos.mpr ht.ne').le

theorem moment_strict (ha : A.PosDef) (hb : B.PosDef) (hab : A.det = B.det)
    (he : A.trace.re < B.trace.re) (ht : 0 < t) :
    (mpow A t).trace.re < (mpow B t).trace.re := by
  obtain ⟨d,hd,heq⟩ := det_scale hb
  obtain ⟨u,hu,hu1,hut⟩ := moment_angle ha hd (by rwa [hab])
  obtain ⟨v,hv,hv1,hvt⟩ := moment_angle hb hd heq
  rw [hu1,hv1,mul_lt_mul_iff_right₀ (by positivity : 0 < 2*d),cosh_lt_cosh] at he
  rw [hut,hvt,mul_lt_mul_iff_right₀ (by positivity : 0 < 2*d^t),cosh_lt_cosh,abs_mul,abs_mul]
  exact mul_lt_mul_of_pos_left he (abs_pos.mpr ht.ne')

end QCert
#print axioms QCert.pair_cosh
#print axioms QCert.det_two
#print axioms QCert.trace_two
#print axioms QCert.moment_angle
#print axioms QCert.det_scale
#print axioms QCert.chord_cancel
#print axioms QCert.moment_high
#print axioms QCert.moment_low
#print axioms QCert.moment_mono
#print axioms QCert.moment_strict
