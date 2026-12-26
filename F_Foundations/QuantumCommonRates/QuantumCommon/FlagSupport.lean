import QuantumCommon.FlagExtract

/-! A separating functional on the missing support yields a positive,
possibly subnormalized rank-one effect. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem escape_ray (B A : Matrix ι ι ℂ) (hb : IsQuantumState B)
    (h : ¬ LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ u : ι → ℂ, u ≠ 0 ∧ star u ⬝ᵥ (A *ᵥ u) = 0 ∧ 0 < (star u ⬝ᵥ (B *ᵥ u)).re := by
  obtain ⟨v, hv⟩ : ∃ v, B *ᵥ v ∉ LinearMap.range A.mulVecLin := by
    by_contra! hh
    apply h
    rintro _ ⟨v,rfl⟩
    exact hh v
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hv
  let u : ι → ℂ := star (fun i : ι => f (fun j => if i = j then 1 else 0))
  have eq (w : ι → ℂ) : star u ⬝ᵥ w = f w := by
    simp only [u,star_star]
    rw [dotProduct_comm]
    conv => rhs; rw [pi_eq_sum_univ w, map_sum]
    simp only [dotProduct,map_smul,smul_eq_mul]
  have hv' : star u ⬝ᵥ (B *ᵥ v) ≠ 0 := by rwa [eq]
  have hu : u ≠ 0 := by
    intro he
    simp [he] at hv'
  refine ⟨u, hu, ?_, ?_⟩
  · rw [eq]
    exact hker (show A *ᵥ u ∈ LinearMap.range A.mulVecLin from ⟨u,rfl⟩)
  · have hcs := psd_cauchy_schwarz hb.1 v u
    have hg := sq_pos_of_pos (norm_pos_iff.mpr hv')
    by_contra! hn
    exact (not_le.mpr hg) (hcs.trans (mul_nonpos_of_nonneg_of_nonpos
      (hb.1.re_dotProduct_nonneg v) hn))

private theorem effect_unit (B E : Matrix ι ι ℂ)
    (hb : IsQuantumState B) (hc : (1-E).PosSemidef) : (E*B).trace.re ≤ 1 := by
  let S := CFC.sqrt B
  have hS : S * Sᴴ = B := by
    have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    rw [hp.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self B hb.1.nonneg
  have hp := (hc.conjTranspose_mul_mul_same S).trace_nonneg
  rw [trace_mul_cycle, hS, trace_mul_comm, Matrix.sub_mul, Matrix.one_mul, trace_sub,
    hb.2, sub_nonneg] at hp
  exact (Complex.le_def.mp hp).1

omit [DecidableEq ι] in
private theorem project_trace (X : Matrix ι ι ℂ) (u : ι → ℂ) (c : ℝ) :
    (((c : ℂ) • vecProj u) * X).trace = (c : ℂ) * (star u ⬝ᵥ (X *ᵥ u)) := by
  rw [Matrix.smul_mul, Matrix.trace_smul, trace_mul_comm, vecProj,
    Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm, smul_eq_mul]

/-- A true support escape yields a flag which never fires on the second
row and succeeds with some fixed positive probability on the first. -/
theorem flag_effect_exists (B A : Matrix ι ι ℂ) (hb : IsQuantumState B)
    (_ha : IsQuantumState A) (h : ¬ LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ E : Matrix ι ι ℂ, ∃ p : ℝ, E.PosSemidef ∧ (1-E).PosSemidef ∧
      (E*A).trace = 0 ∧ (E*B).trace = (p:ℂ) ∧ 0 < p ∧ p ≤ 1 := by
  obtain ⟨u,hu,hua,hub⟩ := escape_ray B A hb h
  have hu1 : u ∈ LinearMap.range (1 : Matrix ι ι ℂ).mulVecLin :=
    ⟨u, Matrix.one_mulVec _⟩
  obtain ⟨c,hc,hc'⟩ :=
    exists_pos_smul_vecProj_le_of_mem_range Matrix.PosSemidef.one hu1 hu
  let E := (c : ℂ) • vecProj u
  have he : E.PosSemidef := (vecProj_posSemidef u).smul
    (by exact_mod_cast hc.le : (0:ℂ) ≤ c)
  have hec : (1-E).PosSemidef := hc'
  refine ⟨E,(E*B).trace.re,he,hec,?_,?_,?_,effect_unit B E hb hec⟩
  · unfold E
    rw [project_trace A u c, hua, mul_zero]
  · unfold E
    rw [project_trace]
    apply Complex.ext
    · simp
    · simp [Complex.mul_im, herm_quad_im_zero hb.1.isHermitian u]
  · unfold E
    rw [project_trace]
    simpa [Complex.mul_re] using mul_pos hc hub

end QuantumCommon
