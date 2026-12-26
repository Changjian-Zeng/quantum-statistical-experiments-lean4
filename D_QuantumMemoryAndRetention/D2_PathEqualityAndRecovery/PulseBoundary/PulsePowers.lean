import QuantumCommon.PulseEquivalence
import TensorVelocity

noncomputable section
namespace QuantumCommon
open LieMemory Matrix BlockDiagMemory Filter Topology NormedSpace Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} (n : ℕ) {X Y H D : Space d} {Ω : Set ℂ} {A : ℂ → Space d}

theorem pulse_tensor_hermitian (hh : H.IsHermitian) : (tensorMatrix n H).IsHermitian := by
  change (tensorMatrix n H)ᴴ = _
  simp only [tensor_expand,conjTranspose_sum,← tensor_site_star,hh.eq]

theorem pulse_tensor_rate (hh : H.IsHermitian) :
    pulseRate (tensorMatrix n H) = (n:ℝ) * pulseRate H := by
  have hi := posSemidef_trace_im_zero (pulse_exp_positive (H := H) hh).posSemidef
  have he : ((trace (exp H)).re : ℂ) = trace (exp H) := by
    simpa only [hi,Complex.ofReal_zero,zero_mul,add_zero] using (trace (exp H)).re_add_im
  have ht : ((trace (exp H))^n).re = (trace (exp H)).re ^ n := by
    rw [← he,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]
  rw [pulseRate,pulseRate,tensor_exp,tensorPowerMat_trace,ht,Real.log_pow,mul_neg]

theorem pulse_tensor_log (hx : X.PosDef) :
    CFC.log (tensorPowerMat X n) = tensorMatrix n (CFC.log X) := by
  have e : exp (tensorMatrix n (CFC.log X)) = tensorPowerMat X n := by
    rw [tensor_exp,CFC.exp_log _ hx.isStrictlyPositive]
  rw [← e]
  exact CFC.log_exp _ (pulse_tensor_hermitian n IsSelfAdjoint.log)

theorem pulse_tensor_row (H D : Space d) :
    pulseRow (tensorMatrix n H) (tensorMatrix n D) = tensorPowerMat (pulseRow H D) n := by
  rw [pulseRow,pulseRow,← map_smul,tensor_exp,tensor_exp,
    tensorPowerMat_mul,tensorPowerMat_mul]

theorem pulse_tensor_direction (hx : X.PosDef) (hy : Y.PosDef) :
    pulseDirection (tensorPowerMat X n) (tensorPowerMat Y n) =
      tensorMatrix n (pulseDirection X Y) := by
  apply pulse_direction_unique (pulse_tensor_hermitian n IsSelfAdjoint.log)
  rw [pulse_tensor_log n hx,pulse_tensor_row]
  exact congrArg (fun B => tensorPowerMat B n) (pulse_canonical_at X hy).2

theorem pulse_tensor_mean (hx : X.PosDef) (hy : Y.PosDef) (t : ℝ) :
    pulseMean (tensorPowerMat X n) (tensorPowerMat Y n) t =
      tensorPowerMat (pulseMean X Y t) n := by
  rw [pulse_mean (tensorPowerMat_posDef hx n) (tensorPowerMat_posDef hy n),
    pulse_mean hx hy,pulse_tensor_log n hx,pulse_tensor_direction n hx hy,
    ← Complex.coe_smul,← map_smul,pulse_tensor_row,Complex.coe_smul]

theorem pulse_tensor_regular (h : pulseRegular Ω A) :
    pulseRegular Ω (fun z => tensorPowerMat (A z) n) := by
  obtain ⟨ha,hc,B,hb⟩ := h
  refine ⟨?_,?_,B^n,?_⟩
  · intro i j z hz
    simp only [tensorPowerMat_apply]
    exact Finset.analyticAt_fun_prod _ (fun k _ => ha (i k) (j k) z hz)
  · intro i j
    simp only [tensorPowerMat_apply]
    exact continuousOn_finsetProd _ (fun k _ => hc (i k) (j k))
  intro z hz i j
  simp only [tensorPowerMat_apply,norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun k _ => hb z hz (i k) (j k))).trans_eq (by simp)

theorem pulse_tensor_factor (h : PulseFactor Ω A H) :
    PulseFactor Ω (fun z => tensorPowerMat (A z) n) (tensorMatrix n H) := by
  obtain ⟨E,he,hi⟩ := h.inverse
  refine ⟨pulse_tensor_regular n h.regular,⟨_,pulse_tensor_regular n he,?_⟩,?_,?_,?_⟩
  · intro z hz
    rw [tensorPowerMat_mul,hi z hz,tensorPowerMat_one]
  · rw [h.origin,tensorPowerMat_one]
  · rw [← map_smul]
    exact tensor_derivative n h.origin h.slope
  · intro t
    rw [Matrix.star_eq_conjTranspose,tensorPowerMat_conjTranspose,tensorPowerMat_mul,
      ← Matrix.star_eq_conjTranspose,h.unit,tensorPowerMat_one]

theorem pulse_tensor_analytic {R : ℝ → Space d} (hr : AnalyticAt ℝ R 0) :
    AnalyticAt ℝ (fun t => tensorPowerMat (R t) n) 0 := by
  let L : (Word d n → Word d n → ℂ) →L[ℝ] Matrix (Word d n) (Word d n) ℂ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h (i j : Word d n) : AnalyticAt ℝ (fun t => tensorPowerMat (R t) n i j) 0 := by
    simp only [tensorPowerMat_apply]
    apply Finset.analyticAt_fun_prod
    intro k _
    let E := (Matrix.entryLinearMap ℝ ℂ (i k) (j k)).toContinuousLinearMap
    exact (E.analyticAt _).comp hr
  have h₁ (i : Word d n) : AnalyticAt ℝ (fun t j => tensorPowerMat (R t) n i j) 0 :=
    AnalyticAt.pi (f := fun j t => tensorPowerMat (R t) n i j) (h i)
  have h₂ : AnalyticAt ℝ (fun t i j => tensorPowerMat (R t) n i j) 0 :=
    AnalyticAt.pi (f := fun i t j => tensorPowerMat (R t) n i j) h₁
  exact (L.analyticAt _).comp h₂

theorem pulse_tensor_profile {J : Type} {a : J} {i : ℂ → J} {r : ℂ → ℝ} {P : J → Space d}
    (hp : PulseProfile Ω a i r P A H) :
    PulseProfile Ω a i r (fun j => tensorPowerMat (P j) n)
      (fun z => tensorPowerMat (A z) n) (tensorMatrix n H) := by
  refine ⟨fun j => tensorPowerMat_posDef (hp.pos j) n,pulse_tensor_factor n hp.factor,?_,?_⟩
  · intro z hz
    rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,hp.edge z hz,
      pulse_tensor_mean n (hp.pos _) (hp.pos _)]
  obtain ⟨R,hR,hT⟩ := hp.tip
  refine ⟨_,pulse_tensor_analytic n hR,?_⟩
  filter_upwards [hT] with t ht
  rw [pulse_tensor_log n (hp.pos _),← map_smul,tensor_exp,tensorPowerMat_mul,ht]

end QuantumCommon
