import QuantumSpectral.ProfileHull
import QuantumSpectral.LinearPeakFaceBlocks
import QuantumSpectral.LinearPeakSlice
import QuantumSpectral.MetricGapSectionHull

/-! First expose an amplitude with fixed phase. On that face a quadratic
polynomial can be used to localize the entire compressed matrix. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {P J : Space m} {f : ℝ}

def amplitude (A Y : Space m) := (CFC.sqrt A * Y).trace

theorem amplitude_poly (A : Space m) : Poly (amplitude A) := by
  unfold amplitude
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  apply poly_sum
  intro i
  apply poly_sum
  intro j
  exact (Poly.const _).mul (Poly.entry j i)

theorem amplitude_at (ha : A ∈ flatStates m) (f : ℝ) :
    amplitude A (f • CFC.sqrt A) = (f : ℂ) := by
  rw [amplitude, Matrix.mul_smul,CFC.sqrt_mul_sqrt_self _ ha.1.nonneg,
    trace_smul,ha.2,Complex.real_smul,mul_one]

theorem small_amplitude (ha : A ∈ flatStates m) (hb : B ∈ flatStates m)
    {Y : Space m} (hy : Y*Yᴴ ≤ Real.exp (-r) • B) (hr : Real.exp (-r) < f^2)
    (hf : 0 ≤ f) : ‖amplitude A Y‖ < f := by
  have sqX : sq (CFC.sqrt A) = 1 := by
    rw [sq,trace_mul_comm,root_cell ha,ha.2,Complex.one_re]
  have sqY := sq_le_of_gram hy
  rw [trace_smul,hb.2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one] at sqY
  have h := sq_cauchy (CFC.sqrt A) Y
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,sqX,Real.sqrt_one,one_mul] at h
  apply h.trans_lt
  rw [← Real.sqrt_sq hf]
  exact Real.sqrt_lt_sqrt (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self Y).trace_nonneg).1 (sqY.trans_lt hr)

theorem exposed_labels (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hf : f = topOverlap A T) (hr : Real.exp (-r) < f^2)
    {Y : Space m} (hy : Y ∈ gramSet (pool T r)) :
    ‖amplitude A Y‖ ≤ f ∧
    (amplitude A Y = (f : ℂ) → (CFC.sqrt A * Y).PosSemidef ∧
      ∃ B ∈ T, Y*Yᴴ ≤ B ∧ rootFidelity A B ≤ f) := by
  have nn : 0 ≤ f := hf.symm ▸ (profile_bound ha ht ct).1
  obtain ⟨Z,hz,k⟩ := hy
  rw [pool_split] at hz
  rcases hz with ⟨W,hw,rfl⟩|h
  · have u := small_amplitude ha hw k hr nn
    refine ⟨u.le,fun e => ?_⟩
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn] at u
    exact False.elim (lt_irrefl _ u)
  have top : rootFidelity A Z ≤ f := hf.symm ▸ (maximal_overlap ha ht ct).2 (mem_image_of_mem _ h)
  have bound := trace_le_rootFidelity (root_cell ha) k
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq] at bound
  refine ⟨bound.trans top,fun e => ⟨?_,Z,h,k,top⟩⟩
  have tr : rootFidelity A Z ≤ (CFC.sqrt A * Y).trace.re := by
    change rootFidelity A Z ≤ (amplitude A Y).re
    rwa [e,Complex.ofReal_re]
  exact (rootFidelity_face k tr).2.1

theorem exposed_hull (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hf : f = topOverlap A T) (hr : Real.exp (-r) < f^2)
    (h : f • CFC.sqrt A ∈ hull (gramSet (pool T r))) :
    f • CFC.sqrt A ∈ hull {Y ∈ gramSet T | CFC.sqrt A * Y = f • A} := by
  have pos : 0 < f := by
    have nn : 0 ≤ f := hf.symm ▸ (profile_bound ha ht ct).1
    apply lt_of_le_of_ne nn
    intro e
    rw [← e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact (Real.exp_pos _).asymm hr
  let E := gramSet (pool T r)
  let g (Y : Space m) := (f : ℂ)⁻¹ * amplitude A Y
  have pg : Poly g := (Poly.const _).mul (amplitude_poly _)
  have ce := compact_grams (pool_compact ht ct r) (pool_pos ht r)
  have bg : ∀ Y ∈ E, ‖g Y‖ ≤ 1 := by
    intro Y hY
    unfold g
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
      inv_mul_le_iff₀ pos,mul_one]
    exact (exposed_labels ha ht ct hf hr hY).1
  have nz : (f:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have at1 : g (f • CFC.sqrt A) = 1 := by unfold g; rw [amplitude_at ha,inv_mul_cancel₀ nz]
  have first := hull_peak_face ce h pg bg at1
  have ce' : IsCompact {Y ∈ E | g Y = 1} := ce.inter_right (isClosed_eq pg.cont continuous_const)
  have z : CFC.sqrt A * (f • CFC.sqrt A) = f • A := by
    rw [Matrix.mul_smul,CFC.sqrt_mul_sqrt_self _ ha.1.nonneg]
  have a (Y : Space m) (hY : Y ∈ {Y ∈ E | g Y = 1}) :
      (CFC.sqrt A * Y).PosSemidef ∧ Y ∈ gramSet T := by
    have ee := hY.2
    unfold g at ee
    have ek := congrArg (fun t : ℂ => (f:ℂ) * t) ee
    change (f:ℂ) * ((f:ℂ)⁻¹ * amplitude A Y) = (f:ℂ) * 1 at ek
    rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul,mul_one] at ek
    obtain ⟨hy,W,hw,w,_⟩ := (exposed_labels ha ht ct hf hr hY.1).2 ek
    exact ⟨hy,W,hw,w⟩
  have second := matrix_slice (D := CFC.sqrt A) ce' first (by
    intro Y hy
    rw [z]
    exact (a Y hy).1.isHermitian.sub (ha.1.smul pos.le).isHermitian)
  intro p pp b hb
  apply second p pp b
  exact fun Y hy => hb Y ⟨(a Y hy.1).2,hy.2.trans z⟩

end QuantumSpectral
