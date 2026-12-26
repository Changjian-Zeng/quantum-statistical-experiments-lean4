import QuantumCommon.SynthesisCore

/-! Order bounds on the relative support of a quantum state. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem calib_range_gram (R : Matrix ι ι ℂ) :
    LinearMap.range (R * Rᴴ).mulVecLin = LinearMap.range R.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq _ (Matrix.rank_self_mul_conjTranspose R)
  rintro _ ⟨x,rfl⟩
  exact ⟨Rᴴ *ᵥ x, Matrix.mulVec_mulVec x _ _⟩

theorem calib_sqrt_factor {A Y : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hy : Y.PosSemidef) (hs : LinearMap.range A.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    ∃ D : Matrix ι ι ℂ, CFC.sqrt A = CFC.sqrt Y * D := by
  have gram (M : Matrix ι ι ℂ) (hm : M.PosSemidef) :
      CFC.sqrt M * (CFC.sqrt M)ᴴ = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hm.nonneg
  have hr : LinearMap.range (CFC.sqrt A).mulVecLin ≤ LinearMap.range (CFC.sqrt Y).mulVecLin := by
    rw [← calib_range_gram (CFC.sqrt A), ← calib_range_gram (CFC.sqrt Y), gram A ha, gram Y hy]
    exact hs
  have hc (j : ι) : ∃ u, CFC.sqrt Y *ᵥ u = (CFC.sqrt A)ᵀ j := by
    apply hr
    refine ⟨Pi.single j 1, ?_⟩
    change CFC.sqrt A *ᵥ Pi.single j 1 = (CFC.sqrt A)ᵀ j
    rw [Matrix.mulVec_single_one]
    rfl
  choose u hu using hc
  refine ⟨Matrix.of fun i j => u j i, ?_⟩
  ext i j
  exact (congrFun (hu j) i).symm

theorem calib_dominated {A Y : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hy : Y.PosSemidef) (hs : LinearMap.range A.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    ∃ c : ℝ, 0 ≤ c ∧ A ≤ (c : ℂ) • Y := by
  obtain ⟨D,hD⟩ := calib_sqrt_factor ha hy hs
  have hd := Matrix.posSemidef_self_mul_conjTranspose D
  refine ⟨(D * Dᴴ).trace.re, posSemidef_trace_re_nonneg hd, ?_⟩
  have hk := loewnerLE_conjTranspose_mul_mul (psd_le_trace_re_smul_one hd) (CFC.sqrt Y)
  have gram (M : Matrix ι ι ℂ) (hm : M.PosSemidef) :
      CFC.sqrt M * (CFC.sqrt M)ᴴ = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hm.nonneg
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gram Y hy,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ Dᴴ, ← Matrix.conjTranspose_mul,
      ← hD, gram A ha] at hk
  exact hk

open Filter Topology

/-- Supported perturbations tending to zero preserve positivity relative to
any fixed positive multiple of the reference matrix. -/
theorem calib_small {A Y : Matrix ι ι ℂ} (ha : A.PosSemidef) (hy : Y.PosSemidef)
    (hs : LinearMap.range A.mulVecLin ≤ LinearMap.range Y.mulVecLin)
    {r : ℝ} (hr : 0 < r) {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ((r : ℂ) • Y + (a n : ℂ) • A).PosSemidef := by
  obtain ⟨c,_,hc⟩ := calib_dominated ha hy hs
  have hg : Tendsto (fun n => r + a n * c) atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x := r)).add (h.mul_const c))
  filter_upwards [hg.eventually (lt_mem_nhds hr)] with n hn
  change 0 < r + a n * c at hn
  rcases le_total 0 (a n) with hp|hp
  · exact (hy.smul (show (0:ℂ) ≤ r by exact_mod_cast hr.le)).add
      (ha.smul (show (0:ℂ) ≤ a n by exact_mod_cast hp))
  · have hle := loewnerLE_smul_of_nonneg (neg_nonneg.mpr hp) hc
    unfold LoewnerLE at hle
    have hh := (hy.smul (show (0:ℂ) ≤ ((r + a n * c : ℝ) : ℂ) by exact_mod_cast hn.le)).add hle
    convert hh using 1
    push_cast
    module

end QuantumCommon
