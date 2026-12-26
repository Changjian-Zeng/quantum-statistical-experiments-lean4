import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Quantum Statistical Experiments, Kraus Channels, Tensor Powers, and Uhlmann Fidelity

This module establishes the foundational operator-algebraic structures on finite-dimensional
complex matrix algebras `Matrix idx idx ℂ`:
* Loewner partial order `LoewnerLE`, density matrices `IsQuantumState`, and strictly positive
  definite states `IsFaithfulState`;
* Rank-one outer products `vecProj` and positive semidefinite range-dominance characterizations;
* Completely positive maps `CPMap` and trace-preserving completely positive channels `CPTPMap`
  via finite Kraus representations, together with composition, isometric-partial-trace channels,
  depolarizing channels, and convex mixtures;
* `n`-fold tensor powers `tensorPowerMat` on word spaces `Fin n → idx`, binary statistical
  experiments `BinaryExperiment`, and preservation of disjoint supports under tensor powers;
* Uhlmann root fidelity `rootFidelity`, finite-dimensional unitary polar decomposition,
  Uhlmann's purification theorem, data processing inequality under `CPTPMap`, and the
  trace inner-product lower bound;
* Joint-exponent envelope `jointExponentEnvelope` and edge penalty kernel `edgePenaltyKernel`.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate
open scoped MatrixOrder ComplexOrder

/-! ## 1. Loewner Order, Quantum States, and Rank-One Projections -/

/-- The Loewner partial order on square complex matrices: `LoewnerLE A B` holds iff `B - A`
is positive semidefinite. -/
def LoewnerLE {idx : Type*} (A B : Matrix idx idx ℂ) : Prop :=
  (B - A).PosSemidef

lemma loewnerLE_iff_le {idx : Type*} (A B : Matrix idx idx ℂ) :
    LoewnerLE A B ↔ A ≤ B := Iff.rfl

lemma loewnerLE_refl {idx : Type*} (A : Matrix idx idx ℂ) : LoewnerLE A A :=
  (loewnerLE_iff_le A A).mpr (le_refl A)

lemma loewnerLE_trans {idx : Type*} {A B C : Matrix idx idx ℂ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE B C) : LoewnerLE A C :=
  (loewnerLE_iff_le A C).mpr (le_trans ((loewnerLE_iff_le A B).mp h1)
    ((loewnerLE_iff_le B C).mp h2))

lemma loewnerLE_antisymm {idx : Type*} {A B : Matrix idx idx ℂ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE B A) : A = B :=
  le_antisymm ((loewnerLE_iff_le A B).mp h1) ((loewnerLE_iff_le B A).mp h2)

lemma loewnerLE_add {idx : Type*} {A B C D : Matrix idx idx ℂ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE C D) : LoewnerLE (A + C) (B + D) :=
  (loewnerLE_iff_le _ _).mpr (add_le_add ((loewnerLE_iff_le A B).mp h1)
    ((loewnerLE_iff_le C D).mp h2))

lemma loewnerLE_smul_of_nonneg {idx : Type*} {A B : Matrix idx idx ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : LoewnerLE A B) :
    LoewnerLE ((c : ℂ) • A) ((c : ℂ) • B) := by
  rw [LoewnerLE, ← smul_sub]
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  exact h.smul hc'

lemma loewnerLE_conjTranspose_mul_mul {idx₁ idx₂ : Type*} [Fintype idx₁]
    {A B : Matrix idx₁ idx₁ ℂ} (h : LoewnerLE A B) (K : Matrix idx₂ idx₁ ℂ) :
    LoewnerLE (K * A * Kᴴ) (K * B * Kᴴ) := by
  rw [LoewnerLE]
  have hsub : K * B * Kᴴ - K * A * Kᴴ = K * (B - A) * Kᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact h.mul_mul_conjTranspose_same K

lemma posSemidef_trace_im_zero {idx : Type*} [Fintype idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) : M.trace.im = 0 := by
  have htr : (0 : ℂ) ≤ M.trace := hM.trace_nonneg
  exact (Complex.le_def.mp htr).2.symm

lemma posSemidef_trace_re_nonneg {idx : Type*} [Fintype idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  have htr : (0 : ℂ) ≤ M.trace := hM.trace_nonneg
  exact (Complex.le_def.mp htr).1

lemma loewnerLE_trace_re {idx : Type*} [Fintype idx]
    {A B : Matrix idx idx ℂ} (h : LoewnerLE A B) : A.trace.re ≤ B.trace.re := by
  have h0 : 0 ≤ (B - A).trace.re := posSemidef_trace_re_nonneg h
  rw [Matrix.trace_sub, Complex.sub_re] at h0
  linarith

/-- A density matrix (quantum state) is a positive semidefinite matrix of trace `1`. -/
def IsQuantumState {idx : Type*} [Fintype idx] (ρ : Matrix idx idx ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A faithful quantum state is a strictly positive definite matrix of trace `1`. -/
def IsFaithfulState {idx : Type*} [Fintype idx] (ρ : Matrix idx idx ℂ) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1

lemma IsFaithfulState.isQuantumState {idx : Type*} [Fintype idx]
    {ρ : Matrix idx idx ℂ} (h : IsFaithfulState ρ) : IsQuantumState ρ :=
  ⟨h.1.posSemidef, h.2⟩

/-- Rank-one outer product `|v⟩⟨v|` associated with a vector `v : idx → ℂ`. -/
def vecProj {idx : Type*} (v : idx → ℂ) : Matrix idx idx ℂ :=
  Matrix.vecMulVec v (star v)

lemma vecProj_apply {idx : Type*} (v : idx → ℂ) (i j : idx) :
    vecProj v i j = v i * star (v j) := rfl

lemma vecProj_posSemidef {idx : Type*} (v : idx → ℂ) : (vecProj v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma vecProj_isHermitian {idx : Type*} (v : idx → ℂ) : (vecProj v).IsHermitian :=
  (vecProj_posSemidef v).isHermitian

lemma vecProj_trace {idx : Type*} [Fintype idx] (v : idx → ℂ) :
    (vecProj v).trace = ∑ i : idx, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, vecProj_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecProj_isQuantumState {idx : Type*} [Fintype idx] {v : idx → ℂ}
    (hv : ∑ i : idx, ‖v i‖ ^ 2 = 1) : IsQuantumState (vecProj v) := by
  refine ⟨vecProj_posSemidef v, ?_⟩
  rw [vecProj_trace]
  exact_mod_cast hv

lemma dotProduct_vecProj_mulVec {idx : Type*} [Fintype idx] (v x : idx → ℂ) :
    star x ⬝ᵥ (vecProj v *ᵥ x) = ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star x ⬝ᵥ (vecProj v *ᵥ x) = (star x ⬝ᵥ v) * star (star x ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, vecProj_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## 2. PSD Cauchy-Schwarz and Support-Dominance Characterization -/

lemma star_dotProduct_self_eq_sum_norm_sq {idx : Type*} [Fintype idx] (v : idx → ℂ) :
    star v ⬝ᵥ v = ((∑ i : idx, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma star_dotProduct_self_eq_zero_iff {idx : Type*} [Fintype idx] (v : idx → ℂ) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [star_dotProduct_self_eq_sum_norm_sq]
  norm_cast
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro hv i _
    simp [hv]

lemma herm_dotProduct_mulVec_symm {idx : Type*} [Fintype idx] {M : Matrix idx idx ℂ}
    (hM : M.IsHermitian) (x y : idx → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (star y ⬝ᵥ (M *ᵥ x)) := by
  symm
  rw [star_dotProduct, star_star, Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec]

lemma herm_quad_im_zero {idx : Type*} [Fintype idx] {M : Matrix idx idx ℂ}
    (hM : M.IsHermitian) (x : idx → ℂ) : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have hconj : (starRingEnd ℂ) (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) :=
    (herm_dotProduct_mulVec_symm hM x x).symm
  exact Complex.conj_eq_iff_im.mp hconj

lemma psd_cauchy_schwarz {idx : Type*} [Fintype idx] {M : Matrix idx idx ℂ}
    (hM : M.PosSemidef) (x y : idx → ℂ) :
    ‖star y ⬝ᵥ (M *ᵥ x)‖ ^ 2 ≤
      (star x ⬝ᵥ (M *ᵥ x)).re * (star y ⬝ᵥ (M *ᵥ y)).re := by
  let z : ℂ := star y ⬝ᵥ (M *ᵥ x)
  by_cases hz : z = 0
  · have hz0 : ‖star y ⬝ᵥ (M *ᵥ x)‖ ^ 2 = 0 := by
      change ‖z‖ ^ 2 = 0
      simp [hz]
    rw [hz0]
    exact mul_nonneg (hM.re_dotProduct_nonneg x) (hM.re_dotProduct_nonneg y)
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let α := (star x ⬝ᵥ (M *ᵥ x)).re
    let β := (star y ⬝ᵥ (M *ᵥ y)).re
    have hquad : ∀ t : ℝ, 0 ≤ α + 2 * t * ‖z‖ + t ^ 2 * β := by
      intro t
      let c : ℂ := ((t / ‖z‖ : ℝ) : ℂ) * z
      have hw := hM.re_dotProduct_nonneg (x + c • y)
      have hexp : star (x + c • y) ⬝ᵥ (M *ᵥ (x + c • y)) =
          star x ⬝ᵥ (M *ᵥ x) + star c * z +
          c * (star x ⬝ᵥ (M *ᵥ y)) + (star c * c) * (star y ⬝ᵥ (M *ᵥ y)) := by
        simp only [z, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hsym : star x ⬝ᵥ (M *ᵥ y) = star z := herm_dotProduct_mulVec_symm hM.1 x y
      rw [hexp, hsym] at hw
      have hconj_z : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc1 : star c * z = ((t * ‖z‖ : ℝ) : ℂ) := by
        dsimp only [c]
        rw [star_mul', RCLike.star_def, Complex.conj_ofReal, mul_assoc, hconj_z]
        push_cast
        field_simp [hnorm_pos.ne']
      have hc2 : c * star z = ((t * ‖z‖ : ℝ) : ℂ) := by
        dsimp only [c]
        rw [RCLike.star_def, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        field_simp [hnorm_pos.ne']
      have hc3 : star c * c = ((t ^ 2 : ℝ) : ℂ) := by
        dsimp only [c]
        rw [star_mul', RCLike.star_def, Complex.conj_ofReal]
        calc (((t / ‖z‖ : ℝ) : ℂ) * (starRingEnd ℂ) z) * (((t / ‖z‖ : ℝ) : ℂ) * z)
            = ((t / ‖z‖ : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) z * z) := by ring
          _ = ((t / ‖z‖ : ℝ) : ℂ) ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hconj_z]
          _ = ((t ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hnorm_pos.ne']
      rw [hc1, hc2, hc3] at hw
      change 0 ≤ ((star x ⬝ᵥ (M *ᵥ x)) + ((t * ‖z‖ : ℝ) : ℂ) + ((t * ‖z‖ : ℝ) : ℂ) +
        ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (M *ᵥ y))).re at hw
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hw
      dsimp only [α, β]
      linarith
    by_cases hβ : β = 0
    · have ht := hquad (-((α + 1) / (2 * ‖z‖)))
      rw [hβ, mul_zero, add_zero] at ht
      have : 2 * (-((α + 1) / (2 * ‖z‖))) * ‖z‖ = -(α + 1) := by
        field_simp [hnorm_pos.ne']
      linarith
    · have hβ_pos : 0 < β := lt_of_le_of_ne (hM.re_dotProduct_nonneg y) (Ne.symm hβ)
      have ht := hquad (-‖z‖ / β)
      have hcalc : α + 2 * (-‖z‖ / β) * ‖z‖ + (-‖z‖ / β) ^ 2 * β =
          (α * β - ‖z‖ ^ 2) / β := by
        field_simp [hβ_pos.ne']
        ring
      rw [hcalc, div_nonneg_iff] at ht
      rcases ht with ⟨hnum, _⟩ | ⟨_, hneg⟩
      · change ‖z‖ ^ 2 ≤ α * β; linarith
      · linarith

/-- If `u ≠ 0` lies in the range of a positive semidefinite matrix `M`, then `M` dominates
a strictly positive multiple of the rank-one projection `vecProj u`. -/
theorem exists_pos_smul_vecProj_le_of_mem_range {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef)
    {u : idx → ℂ} (hu_mem : u ∈ LinearMap.range M.mulVecLin) (hu_ne : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ LoewnerLE ((c : ℂ) • vecProj u) M := by
  rcases hu_mem with ⟨w, hw⟩
  have hMw : M *ᵥ w = u := hw
  have hu_norm_pos : 0 < ‖star u ⬝ᵥ u‖ := by
    have hne : star u ⬝ᵥ u ≠ 0 := (star_dotProduct_self_eq_zero_iff u).not.mpr hu_ne
    exact norm_pos_iff.mpr hne
  have hcs_u := psd_cauchy_schwarz hM w u
  let α : ℝ := (star w ⬝ᵥ (M *ᵥ w)).re
  have hα_pos : 0 < α := by
    by_contra hle
    have hle' : α ≤ 0 := not_lt.mp hle
    have h0 : α = 0 := le_antisymm hle' (hM.re_dotProduct_nonneg w)
    have hcs_u' : ‖star u ⬝ᵥ u‖ ^ 2 ≤ α * (star u ⬝ᵥ (M *ᵥ u)).re := by
      simpa [hMw, α] using hcs_u
    rw [h0, zero_mul] at hcs_u'
    have : 0 < ‖star u ⬝ᵥ u‖ ^ 2 := sq_pos_of_pos hu_norm_pos
    linarith
  refine ⟨1 / α, one_div_pos.mpr hα_pos, ?_⟩
  rw [LoewnerLE]
  have hHerm : (M - ((1 / α : ℝ) : ℂ) • vecProj u).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hM.1.eq, (vecProj_isHermitian u).eq, RCLike.star_def, Complex.conj_ofReal]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x => ?_⟩
  have him : (star x ⬝ᵥ ((M - ((1 / α : ℝ) : ℂ) • vecProj u) *ᵥ x)).im = 0 :=
    herm_quad_im_zero hHerm x
  rw [Complex.le_def]
  refine ⟨?_, him.symm⟩
  have hexp : (star x ⬝ᵥ ((M - ((1 / α : ℝ) : ℂ) • vecProj u) *ᵥ x)).re =
      (star x ⬝ᵥ (M *ᵥ x)).re - (1 / α) * ‖star x ⬝ᵥ u‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_vecProj_mulVec, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
  rw [Complex.zero_re, hexp]
  have hcs_x := psd_cauchy_schwarz hM x w
  have hsym : star w ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ u) := by
    rw [← hMw, herm_dotProduct_mulVec_symm hM.1 w x]
  rw [hsym, norm_star] at hcs_x
  have hdiv : (1 / α) * ‖star x ⬝ᵥ u‖ ^ 2 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
    rw [one_div_mul_eq_div, div_le_iff₀ hα_pos]
    dsimp only [α]
    linarith
  linarith

/-- Conversely, if a positive semidefinite matrix `M` dominates `c • vecProj u` with `c > 0`,
then `u` belongs to the range of `M`. -/
theorem mem_range_of_pos_smul_vecProj_le {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef)
    {u : idx → ℂ} {c : ℝ} (hc : 0 < c) (hle : LoewnerLE ((c : ℂ) • vecProj u) M) :
    u ∈ LinearMap.range M.mulVecLin := by
  have h_orth : ∀ z : idx → ℂ, M *ᵥ z = 0 → star z ⬝ᵥ u = 0 := by
    intro z hz
    have hq := hle.re_dotProduct_nonneg z
    have hexp : (star z ⬝ᵥ ((M - (c : ℂ) • vecProj u) *ᵥ z)).re =
        -(c * ‖star z ⬝ᵥ u‖ ^ 2) := by
      rw [Matrix.sub_mulVec, hz, Matrix.smul_mulVec, zero_sub, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, dotProduct_vecProj_mulVec, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        zero_mul, sub_zero]
    change 0 ≤ (star z ⬝ᵥ ((M - (c : ℂ) • vecProj u) *ᵥ z)).re at hq
    rw [hexp] at hq
    have h0 : ‖star z ⬝ᵥ u‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖star z ⬝ᵥ u‖ = 0 := by nlinarith [norm_nonneg (star z ⬝ᵥ u)]
    exact norm_eq_zero.mp hnorm0
  let U := (WithLp.equiv 2 (idx → ℂ)).symm
  let T : EuclideanSpace ℂ idx →ₗ[ℂ] EuclideanSpace ℂ idx :=
    { toFun := fun x => U (M *ᵥ x.ofLp)
      map_add' := fun x y => (WithLp.equiv 2 (idx → ℂ)).injective (by simp [U, Matrix.mulVec_add])
      map_smul' := fun r x => (WithLp.equiv 2 (idx → ℂ)).injective (by simp [U, Matrix.mulVec_smul]) }
  have h_mem_eucl : U u ∈ LinearMap.range T := by
    have hT_symm : ∀ x y : EuclideanSpace ℂ idx, inner ℂ (T x) y = inner ℂ x (T y) := by
      intro x y
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
        U, WithLp.equiv_symm_apply]
      rw [dotProduct_comm y.ofLp, dotProduct_comm (M *ᵥ y.ofLp),
        Matrix.star_mulVec, hM.1.eq, ← Matrix.dotProduct_mulVec]
    have h_perp : U u ∈ (LinearMap.ker T)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      have hz' : M *ᵥ z.ofLp = 0 := by
        have := congr_arg WithLp.ofLp hz
        simpa [T, U] using this
      simp only [EuclideanSpace.inner_eq_star_dotProduct, U, WithLp.equiv_symm_apply]
      rw [dotProduct_comm]
      exact h_orth z.ofLp hz'
    have h_ker_eq : (LinearMap.range T)ᗮ = LinearMap.ker T := by
      ext z
      simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, LinearMap.mem_ker]
      constructor
      · intro h
        have hself := h (T z)
        rw [hT_symm (T z) z, inner_self_eq_zero] at hself
        exact hself
      · intro hz y
        rw [hT_symm y z, hz, inner_zero_right]
    rw [← h_ker_eq, Submodule.orthogonal_orthogonal] at h_perp
    exact h_perp
  rcases h_mem_eucl with ⟨w, hw⟩
  refine ⟨w.ofLp, ?_⟩
  have := congr_arg WithLp.ofLp hw
  simpa [T, U] using this

/-- Every positive semidefinite matrix `M` is bounded above in the Loewner order by
`M.trace.re • 1`. -/
lemma psd_le_trace_re_smul_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) :
    LoewnerLE M ((M.trace.re : ℂ) • (1 : Matrix idx idx ℂ)) := by
  have hHerm := hM.isHermitian
  let U : Matrix idx idx ℂ := hHerm.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hHerm.eigenvectorUnitary.2
  let c : ℝ := M.trace.re
  have htr : c = ∑ i : idx, hHerm.eigenvalues i := by
    dsimp only [c]
    rw [hHerm.trace_eq_sum_eigenvalues]
    simp
  have h_eig_le : ∀ i : idx, hHerm.eigenvalues i ≤ c := by
    intro i
    rw [htr]
    exact Finset.single_le_sum (fun j _ => hM.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hspec : M = U * diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * Uᴴ := by
    have h := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hone : ((c : ℂ) • (1 : Matrix idx idx ℂ)) =
      U * diagonal (fun _ : idx => (c : ℂ)) * Uᴴ := by
    have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
    have hdiag_c : (c : ℂ) • (1 : Matrix idx idx ℂ) = diagonal (fun _ : idx => (c : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc ((c : ℂ) • (1 : Matrix idx idx ℂ))
        = (c : ℂ) • (U * Uᴴ) := by rw [hUU]
      _ = U * ((c : ℂ) • (1 : Matrix idx idx ℂ)) * Uᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = U * diagonal (fun _ : idx => (c : ℂ)) * Uᴴ := by rw [hdiag_c]
  change ((c : ℂ) • (1 : Matrix idx idx ℂ) - M).PosSemidef
  rw [hone, hspec]
  have hsub : U * diagonal (fun _ : idx => (c : ℂ)) * Uᴴ -
      U * diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * Uᴴ =
      U * diagonal (fun i : idx => ((c - hHerm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have : (0 : ℝ) ≤ c - hHerm.eigenvalues i := sub_nonneg.mpr (h_eig_le i)
  exact_mod_cast this

lemma psd_le_one_of_trace_re_le_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) (htr : M.trace.re ≤ 1) :
    LoewnerLE M 1 := by
  refine loewnerLE_trans (psd_le_trace_re_smul_one hM) ?_
  rw [LoewnerLE]
  have hsub : (1 : Matrix idx idx ℂ) - (M.trace.re : ℂ) • (1 : Matrix idx idx ℂ) =
      ((1 - M.trace.re : ℝ) : ℂ) • (1 : Matrix idx idx ℂ) := by
    ext i j
    simp [sub_mul]
  rw [hsub]
  have hc : (0 : ℂ) ≤ ((1 - M.trace.re : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ 1 - M.trace.re := sub_nonneg.mpr htr
    exact_mod_cast this
  exact Matrix.PosSemidef.one.smul hc

/-! ## 3. Completely Positive Maps and CPTP Quantum Channels -/

/-- A completely positive map represented by a finite family of Kraus operators. -/
structure CPMap (idx₁ idx₂ : Type*) [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] where
  krausLen : ℕ
  kraus : Fin krausLen → Matrix idx₂ idx₁ ℂ

namespace CPMap

variable {idx₁ idx₂ idx₃ : Type*} [Fintype idx₁] [DecidableEq idx₁]
  [Fintype idx₂] [DecidableEq idx₂] [Fintype idx₃] [DecidableEq idx₃]

/-- Action of a completely positive map `Φ(X) = ∑_r K_r X K_rᴴ`. -/
def apply (Φ : CPMap idx₁ idx₂) (X : Matrix idx₁ idx₁ ℂ) : Matrix idx₂ idx₂ ℂ :=
  ∑ r : Fin Φ.krausLen, Φ.kraus r * X * (Φ.kraus r)ᴴ

/-- The dual identity image `∑_r K_rᴴ K_r`. -/
def krausSum (Φ : CPMap idx₁ idx₂) : Matrix idx₁ idx₁ ℂ :=
  ∑ r : Fin Φ.krausLen, (Φ.kraus r)ᴴ * Φ.kraus r

lemma apply_zero (Φ : CPMap idx₁ idx₂) : Φ.apply 0 = 0 := by
  simp [apply]

lemma apply_add (Φ : CPMap idx₁ idx₂) (X Y : Matrix idx₁ idx₁ ℂ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma apply_sub (Φ : CPMap idx₁ idx₂) (X Y : Matrix idx₁ idx₁ ℂ) :
    Φ.apply (X - Y) = Φ.apply X - Φ.apply Y := by
  simp only [apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma apply_smul (Φ : CPMap idx₁ idx₂) (c : ℂ) (X : Matrix idx₁ idx₁ ℂ) :
    Φ.apply (c • X) = c • Φ.apply X := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Bundled `ℂ`-linear map associated with a `CPMap`. -/
def toLinearMap (Φ : CPMap idx₁ idx₂) : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ where
  toFun := Φ.apply
  map_add' := Φ.apply_add
  map_smul' := Φ.apply_smul

lemma apply_conjTranspose (Φ : CPMap idx₁ idx₂) (X : Matrix idx₁ idx₁ ℂ) :
    (Φ.apply X)ᴴ = Φ.apply Xᴴ := by
  simp only [apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma apply_isHermitian (Φ : CPMap idx₁ idx₂) {X : Matrix idx₁ idx₁ ℂ}
    (hX : X.IsHermitian) : (Φ.apply X).IsHermitian := by
  rw [Matrix.IsHermitian, apply_conjTranspose, hX.eq]

lemma apply_posSemidef (Φ : CPMap idx₁ idx₂) {X : Matrix idx₁ idx₁ ℂ}
    (hX : X.PosSemidef) : (Φ.apply X).PosSemidef := by
  unfold apply
  exact Matrix.posSemidef_sum _ fun r _ => hX.mul_mul_conjTranspose_same (Φ.kraus r)

lemma apply_loewnerLE (Φ : CPMap idx₁ idx₂) {X Y : Matrix idx₁ idx₁ ℂ}
    (h : LoewnerLE X Y) : LoewnerLE (Φ.apply X) (Φ.apply Y) := by
  rw [LoewnerLE, ← apply_sub]
  exact Φ.apply_posSemidef h

lemma apply_trace (Φ : CPMap idx₁ idx₂) (X : Matrix idx₁ idx₁ ℂ) :
    (Φ.apply X).trace = (Φ.krausSum * X).trace := by
  simp only [apply, krausSum, Matrix.trace_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.trace_mul_cycle (Φ.kraus r) X (Φ.kraus r)ᴴ]

end CPMap

/-- A completely positive trace-preserving (CPTP) quantum channel. -/
structure CPTPMap (idx₁ idx₂ : Type*) [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] extends CPMap idx₁ idx₂ where
  trace_preserving : ∑ r : Fin krausLen, (kraus r)ᴴ * kraus r = 1

namespace CPTPMap

variable {idx₁ idx₂ idx₃ : Type*} [Fintype idx₁] [DecidableEq idx₁]
  [Fintype idx₂] [DecidableEq idx₂] [Fintype idx₃] [DecidableEq idx₃]

/-- Action of a CPTP channel on a matrix. -/
def apply (Φ : CPTPMap idx₁ idx₂) (X : Matrix idx₁ idx₁ ℂ) : Matrix idx₂ idx₂ ℂ :=
  Φ.toCPMap.apply X

/-- Bundled `ℂ`-linear map of a CPTP channel. -/
def toLinearMap (Φ : CPTPMap idx₁ idx₂) : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ :=
  Φ.toCPMap.toLinearMap

lemma apply_zero (Φ : CPTPMap idx₁ idx₂) : Φ.apply 0 = 0 := Φ.toCPMap.apply_zero

lemma apply_add (Φ : CPTPMap idx₁ idx₂) (X Y : Matrix idx₁ idx₁ ℂ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := Φ.toCPMap.apply_add X Y

lemma apply_sub (Φ : CPTPMap idx₁ idx₂) (X Y : Matrix idx₁ idx₁ ℂ) :
    Φ.apply (X - Y) = Φ.apply X - Φ.apply Y := Φ.toCPMap.apply_sub X Y

lemma apply_smul (Φ : CPTPMap idx₁ idx₂) (c : ℂ) (X : Matrix idx₁ idx₁ ℂ) :
    Φ.apply (c • X) = c • Φ.apply X := Φ.toCPMap.apply_smul c X

lemma apply_conjTranspose (Φ : CPTPMap idx₁ idx₂) (X : Matrix idx₁ idx₁ ℂ) :
    (Φ.apply X)ᴴ = Φ.apply Xᴴ := Φ.toCPMap.apply_conjTranspose X

lemma apply_isHermitian (Φ : CPTPMap idx₁ idx₂) {X : Matrix idx₁ idx₁ ℂ}
    (hX : X.IsHermitian) : (Φ.apply X).IsHermitian := Φ.toCPMap.apply_isHermitian hX

lemma apply_posSemidef (Φ : CPTPMap idx₁ idx₂) {X : Matrix idx₁ idx₁ ℂ}
    (hX : X.PosSemidef) : (Φ.apply X).PosSemidef := Φ.toCPMap.apply_posSemidef hX

lemma apply_loewnerLE (Φ : CPTPMap idx₁ idx₂) {X Y : Matrix idx₁ idx₁ ℂ}
    (h : LoewnerLE X Y) : LoewnerLE (Φ.apply X) (Φ.apply Y) := Φ.toCPMap.apply_loewnerLE h

lemma apply_trace (Φ : CPTPMap idx₁ idx₂) (X : Matrix idx₁ idx₁ ℂ) :
    (Φ.apply X).trace = X.trace := by
  rw [apply, CPMap.apply_trace, CPMap.krausSum, Φ.trace_preserving, Matrix.one_mul]

lemma apply_isQuantumState (Φ : CPTPMap idx₁ idx₂) {ρ : Matrix idx₁ idx₁ ℂ}
    (hρ : IsQuantumState ρ) : IsQuantumState (Φ.apply ρ) :=
  ⟨Φ.apply_posSemidef hρ.1, by rw [Φ.apply_trace, hρ.2]⟩

/-- The identity CPTP channel. -/
def id (idx : Type*) [Fintype idx] [DecidableEq idx] : CPTPMap idx idx where
  krausLen := 1
  kraus := fun _ => 1
  trace_preserving := by
    rw [Fintype.sum_unique]
    simp

@[simp]
lemma id_apply {idx : Type*} [Fintype idx] [DecidableEq idx] (X : Matrix idx idx ℂ) :
    (CPTPMap.id idx).apply X = X := by
  change ∑ _r : Fin 1, (1 : Matrix idx idx ℂ) * X * (1 : Matrix idx idx ℂ)ᴴ = X
  rw [Fintype.sum_unique]
  simp

/-- Composition of two CPTP channels `Φ₂ ∘ Φ₁`. -/
def comp (Φ₂ : CPTPMap idx₂ idx₃) (Φ₁ : CPTPMap idx₁ idx₂) : CPTPMap idx₁ idx₃ where
  krausLen := Φ₂.krausLen * Φ₁.krausLen
  kraus := fun r =>
    let p := finProdFinEquiv.symm r
    Φ₂.kraus p.1 * Φ₁.kraus p.2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    calc ∑ x : Fin Φ₂.krausLen, ∑ y : Fin Φ₁.krausLen,
          ((Φ₁.kraus y)ᴴ * (Φ₂.kraus x)ᴴ) * (Φ₂.kraus x * Φ₁.kraus y)
        = ∑ y : Fin Φ₁.krausLen, (Φ₁.kraus y)ᴴ *
            (∑ x : Fin Φ₂.krausLen, (Φ₂.kraus x)ᴴ * Φ₂.kraus x) * Φ₁.kraus y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ y : Fin Φ₁.krausLen, (Φ₁.kraus y)ᴴ * Φ₁.kraus y := by
          simp [Φ₂.trace_preserving]
      _ = 1 := Φ₁.trace_preserving

lemma comp_apply (Φ₂ : CPTPMap idx₂ idx₃) (Φ₁ : CPTPMap idx₁ idx₂)
    (X : Matrix idx₁ idx₁ ℂ) :
    (Φ₂.comp Φ₁).apply X = Φ₂.apply (Φ₁.apply X) := by
  change ∑ r : Fin (Φ₂.krausLen * Φ₁.krausLen),
      (Φ₂.kraus (finProdFinEquiv.symm r).1 * Φ₁.kraus (finProdFinEquiv.symm r).2) * X *
      (Φ₂.kraus (finProdFinEquiv.symm r).1 * Φ₁.kraus (finProdFinEquiv.symm r).2)ᴴ =
    ∑ r₂ : Fin Φ₂.krausLen, Φ₂.kraus r₂ *
      (∑ r₁ : Fin Φ₁.krausLen, Φ₁.kraus r₁ * X * (Φ₁.kraus r₁)ᴴ) * (Φ₂.kraus r₂)ᴴ
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- Isometric dilation followed by partial trace over `env`: given `V : Matrix (idx₂ × env) idx₁ ℂ`
with `Vᴴ * V = 1`, `ofIsometry V hV` realizes `X ↦ Tr_env(V X Vᴴ)`. -/
def ofIsometry {env : Type*} [Fintype env] [DecidableEq env]
    (V : Matrix (idx₂ × env) idx₁ ℂ) (hV : Vᴴ * V = 1) : CPTPMap idx₁ idx₂ where
  krausLen := Fintype.card env
  kraus := fun r =>
    let e := (Fintype.equivFin env).symm r
    Matrix.of fun a i => V (a, e) i
  trace_preserving := by
    ext i j
    rw [← (Fintype.equivFin env).sum_comp]
    simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← hV]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]

lemma ofIsometry_apply {env : Type*} [Fintype env] [DecidableEq env]
    (V : Matrix (idx₂ × env) idx₁ ℂ) (hV : Vᴴ * V = 1)
    (X : Matrix idx₁ idx₁ ℂ) (a b : idx₂) :
    (ofIsometry V hV).apply X a b =
      ∑ e : env, (V * X * Vᴴ) (a, e) (b, e) := by
  let K : env → Matrix idx₂ idx₁ ℂ := fun e => Matrix.of fun a' i => V (a', e) i
  change (∑ r : Fin (Fintype.card env),
      K ((Fintype.equivFin env).symm r) * X * (K ((Fintype.equivFin env).symm r))ᴴ) a b =
    ∑ e : env, (V * X * Vᴴ) (a, e) (b, e)
  rw [← (Fintype.equivFin env).sum_comp]
  simp only [Equiv.symm_apply_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]

/-- Complete depolarizing channel sending `X` to `(Tr(X) / |idx₂|) • I`. -/
def depolarizing (idx₁ idx₂ : Type*) [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] [Nonempty idx₂] : CPTPMap idx₁ idx₂ where
  krausLen := Fintype.card (idx₂ × idx₁)
  kraus := fun r =>
    let p := (Fintype.equivFin (idx₂ × idx₁)).symm r
    ((1 / Real.sqrt (Fintype.card idx₂) : ℝ) : ℂ) • Matrix.single p.1 p.2 1
  trace_preserving := by
    have hcard_pos : (0 : ℝ) < Fintype.card idx₂ := Nat.cast_pos.mpr Fintype.card_pos
    let s : ℂ := ((1 / Real.sqrt (Fintype.card idx₂) : ℝ) : ℂ)
    have hs_conj : star s = s := by
      simp [s, RCLike.star_def]
    have hsq : s * s = ((1 / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ) := by
      dsimp only [s]
      norm_cast
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hcard_pos)]
    change (∑ r : Fin (Fintype.card (idx₂ × idx₁)),
      (s • Matrix.single ((Fintype.equivFin (idx₂ × idx₁)).symm r).1
          ((Fintype.equivFin (idx₂ × idx₁)).symm r).2 (1 : ℂ))ᴴ *
        (s • Matrix.single ((Fintype.equivFin (idx₂ × idx₁)).symm r).1
          ((Fintype.equivFin (idx₂ × idx₁)).symm r).2 (1 : ℂ))) = 1
    rw [← (Fintype.equivFin (idx₂ × idx₁)).sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_smul,
      hs_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.conjTranspose_single,
      star_one]
    have hsingle_mul : ∀ (a : idx₂) (y : idx₁),
        Matrix.single y a (1 : ℂ) * Matrix.single a y (1 : ℂ) = Matrix.single y y (1 : ℂ) := by
      intro a y
      ext i j
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hyi : y = i <;> by_cases hyj : y = j <;> simp [hyi, hyj]
      · intro c _ hca; simp [hca.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    simp_rw [hsingle_mul]
    have hsum_y : (∑ y : idx₁, Matrix.single y y (1 : ℂ)) = (1 : Matrix idx₁ idx₁ ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [hyi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y = i
        · subst hy; simp [hij]
        · simp [hy]
    simp_rw [← Finset.smul_sum, hsum_y]
    ext i j
    simp only [Finset.sum_const, Finset.card_univ, Matrix.smul_apply, nsmul_eq_mul,
      smul_eq_mul, Matrix.one_apply, Matrix.natCast_apply, mul_one]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hne : (Fintype.card idx₂ : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      push_cast
      field_simp [hne]
    · simp [hij]

lemma depolarizing_apply [Nonempty idx₂] (X : Matrix idx₁ idx₁ ℂ) :
    (depolarizing idx₁ idx₂).apply X =
      (X.trace * ((1 / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ)) • (1 : Matrix idx₂ idx₂ ℂ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card idx₂ := Nat.cast_pos.mpr Fintype.card_pos
  let s : ℂ := ((1 / Real.sqrt (Fintype.card idx₂) : ℝ) : ℂ)
  have hs_conj : star s = s := by simp [s, RCLike.star_def]
  have hsq : s * s = ((1 / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ) := by
    dsimp only [s]
    norm_cast
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hcard_pos)]
  change (∑ r : Fin (Fintype.card (idx₂ × idx₁)),
    (s • Matrix.single ((Fintype.equivFin (idx₂ × idx₁)).symm r).1
        ((Fintype.equivFin (idx₂ × idx₁)).symm r).2 (1 : ℂ)) * X *
      (s • Matrix.single ((Fintype.equivFin (idx₂ × idx₁)).symm r).1
        ((Fintype.equivFin (idx₂ × idx₁)).symm r).2 (1 : ℂ))ᴴ) =
    (X.trace * ((1 / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ)) • (1 : Matrix idx₂ idx₂ ℂ)
  rw [← (Fintype.equivFin (idx₂ × idx₁)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_smul,
    hs_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.conjTranspose_single,
    star_one]
  have htriple : ∀ (c : idx₂) (y : idx₁),
      Matrix.single c y (1 : ℂ) * X * Matrix.single y c (1 : ℂ) =
      X y y • Matrix.single c c (1 : ℂ) := by
    intro c y
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hca, hcb]
      · intro m _ hmy; simp [hmy.symm]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    · intro k _ hky; simp [hky.symm]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  simp_rw [htriple]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a]
    · simp only [and_self, ↓reduceIte, mul_one]
      rw [← Finset.mul_sum, mul_comm]
      rfl
    · intro c _ hca; simp [hca]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hca : c = a
    · subst hca; simp [hab]
    · simp [hca]

/-- Convex mixture `(1 - ζ) Φ₀ + ζ Φ₁` of two CPTP channels for `ζ ∈ [0, 1]`. -/
def convexComb (Φ₀ Φ₁ : CPTPMap idx₁ idx₂) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) : CPTPMap idx₁ idx₂ where
  krausLen := Φ₀.krausLen + Φ₁.krausLen
  kraus := Fin.addCases
    (fun r => ((Real.sqrt (1 - ζ) : ℝ) : ℂ) • Φ₀.kraus r)
    (fun r => ((Real.sqrt ζ : ℝ) : ℂ) • Φ₁.kraus r)
  trace_preserving := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
    have h1 : ((Real.sqrt (1 - ζ) : ℝ) : ℂ) * ((Real.sqrt (1 - ζ) : ℝ) : ℂ) =
        ((1 - ζ : ℝ) : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (sub_nonneg.mpr hζ1)
    have h2 : ((Real.sqrt ζ : ℝ) : ℂ) * ((Real.sqrt ζ : ℝ) : ℂ) = (ζ : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hζ0
    simp_rw [h1, h2, ← Finset.smul_sum, Φ₀.trace_preserving, Φ₁.trace_preserving]
    rw [← add_smul]
    have hsum : ((1 - ζ : ℝ) : ℂ) + (ζ : ℂ) = 1 := by push_cast; ring
    rw [hsum, one_smul]

lemma convexComb_apply (Φ₀ Φ₁ : CPTPMap idx₁ idx₂) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (X : Matrix idx₁ idx₁ ℂ) :
    (convexComb Φ₀ Φ₁ ζ hζ0 hζ1).apply X =
      ((1 - ζ : ℝ) : ℂ) • Φ₀.apply X + (ζ : ℂ) • Φ₁.apply X := by
  let K : Fin (Φ₀.krausLen + Φ₁.krausLen) → Matrix idx₂ idx₁ ℂ :=
    Fin.addCases
      (fun r => ((Real.sqrt (1 - ζ) : ℝ) : ℂ) • Φ₀.kraus r)
      (fun r => ((Real.sqrt ζ : ℝ) : ℂ) • Φ₁.kraus r)
  change (∑ r : Fin (Φ₀.krausLen + Φ₁.krausLen), K r * X * (K r)ᴴ) =
    ((1 - ζ : ℝ) : ℂ) • Φ₀.apply X + (ζ : ℂ) • Φ₁.apply X
  rw [Fin.sum_univ_add]
  simp only [K, Fin.addCases_left, Fin.addCases_right, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
  have h1 : ((Real.sqrt (1 - ζ) : ℝ) : ℂ) * ((Real.sqrt (1 - ζ) : ℝ) : ℂ) =
      ((1 - ζ : ℝ) : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (sub_nonneg.mpr hζ1)
  have h2 : ((Real.sqrt ζ : ℝ) : ℂ) * ((Real.sqrt ζ : ℝ) : ℂ) = (ζ : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hζ0
  simp_rw [h1, h2, ← Finset.smul_sum]
  rfl

end CPTPMap

/-! ## 4. Tensor Powers of Matrices and Binary Quantum Experiments -/

/-- `n`-fold tensor power `A^{\otimes n}` indexed by `n`-letter words `Fin n → idx`. -/
def tensorPowerMat {idx : Type*} (A : Matrix idx idx ℂ) (n : ℕ) :
    Matrix (Fin n → idx) (Fin n → idx) ℂ :=
  Matrix.of fun x y => ∏ t : Fin n, A (x t) (y t)

lemma tensorPowerMat_apply {idx : Type*} (A : Matrix idx idx ℂ) (n : ℕ)
    (x y : Fin n → idx) :
    tensorPowerMat A n x y = ∏ t : Fin n, A (x t) (y t) := rfl

lemma tensorPowerMat_mul {idx : Type*} [Fintype idx]
    (A B : Matrix idx idx ℂ) (n : ℕ) :
    tensorPowerMat A n * tensorPowerMat B n = tensorPowerMat (A * B) n := by
  ext x y
  rw [Matrix.mul_apply, tensorPowerMat_apply]
  simp only [tensorPowerMat_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => A (x t) j * B j (y t))).symm

lemma tensorPowerMat_conjTranspose {idx : Type*} (A : Matrix idx idx ℂ) (n : ℕ) :
    (tensorPowerMat A n)ᴴ = tensorPowerMat Aᴴ n := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorPowerMat_apply, RCLike.star_def, map_prod]

lemma tensorPowerMat_one {idx : Type*} [DecidableEq idx] (n : ℕ) :
    tensorPowerMat (1 : Matrix idx idx ℂ) n = 1 := by
  ext x y
  simp only [tensorPowerMat_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    obtain ⟨t, ht⟩ : ∃ t : Fin n, x t ≠ y t := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma tensorPowerMat_trace {idx : Type*} [Fintype idx] (A : Matrix idx idx ℂ) (n : ℕ) :
    (tensorPowerMat A n).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, tensorPowerMat_apply]
  have : (∑ i : idx, A i i) ^ n = ∏ _t : Fin n, ∑ i : idx, A i i := by
    simp [Finset.prod_const]
  rw [this, Fintype.prod_sum]

lemma tensorPowerMat_isHermitian {idx : Type*} {A : Matrix idx idx ℂ}
    (hA : A.IsHermitian) (n : ℕ) : (tensorPowerMat A n).IsHermitian := by
  rw [Matrix.IsHermitian, tensorPowerMat_conjTranspose, hA.eq]

lemma tensorPowerMat_posSemidef {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : A.PosSemidef) (n : ℕ) :
    (tensorPowerMat A n).PosSemidef := by
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSS : Sᴴ * S = A := by
    rw [hS_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hEq : tensorPowerMat A n = (tensorPowerMat S n)ᴴ * tensorPowerMat S n := by
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hSS]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self (tensorPowerMat S n)

lemma tensorPowerMat_posDef {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : A.PosDef) (n : ℕ) :
    (tensorPowerMat A n).PosDef := by
  have hpsd : (tensorPowerMat A n).PosSemidef := tensorPowerMat_posSemidef hA.posSemidef n
  rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd]
  obtain ⟨A_inv, h_inv⟩ := hA.isUnit.exists_left_inv
  have h_prod : tensorPowerMat A_inv n * tensorPowerMat A n = 1 := by
    rw [tensorPowerMat_mul, h_inv, tensorPowerMat_one]
  intro u v huv
  have := congr_arg (tensorPowerMat A_inv n).mulVec huv
  simpa [Matrix.mulVec_mulVec, h_prod] using this

lemma tensorPowerMat_isQuantumState {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ρ : Matrix idx idx ℂ} (hρ : IsQuantumState ρ) (n : ℕ) :
    IsQuantumState (tensorPowerMat ρ n) :=
  ⟨tensorPowerMat_posSemidef hρ.1 n, by rw [tensorPowerMat_trace, hρ.2, one_pow]⟩

lemma tensorPowerMat_isFaithfulState {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ρ : Matrix idx idx ℂ} (hρ : IsFaithfulState ρ) (n : ℕ) :
    IsFaithfulState (tensorPowerMat ρ n) :=
  ⟨tensorPowerMat_posDef hρ.1 n, by rw [tensorPowerMat_trace, hρ.2, one_pow]⟩

/-- If `C` and `D` have disjoint ranges (`range(C) ∩ range(D) = {0}`), then for every `m ≥ 1`
their `m`-fold tensor powers `C^{\otimes m}` and `D^{\otimes m}` also have disjoint ranges. -/
theorem tensorPowerMat_disjoint_range {idx : Type*} [Fintype idx] [DecidableEq idx]
    (C D : Matrix idx idx ℂ)
    (hdisj : LinearMap.range C.mulVecLin ⊓ LinearMap.range D.mulVecLin = ⊥)
    {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.range (tensorPowerMat C m).mulVecLin ⊓
      LinearMap.range (tensorPowerMat D m).mulVecLin = ⊥ := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [Submodule.eq_bot_iff]
  intro v hv
  rcases hv with ⟨⟨wC, hwC⟩, ⟨wD, hwD⟩⟩
  funext x
  let slice : idx → ℂ := fun i => v (Function.update x 0 i)
  have hslice_mem : ∀ (M : Matrix idx idx ℂ) (w : (Fin m → idx) → ℂ),
      tensorPowerMat M m *ᵥ w = v → slice ∈ LinearMap.range M.mulVecLin := by
    intro M w hw
    let w_proj : idx → ℂ := fun j =>
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → idx => y 0 = j),
        (∏ t ∈ Finset.univ.erase (0 : Fin m), M (x t) (y t)) * w y
    refine ⟨w_proj, ?_⟩
    funext i
    change ∑ j : idx, M i j * w_proj j = v (Function.update x 0 i)
    rw [← hw]
    simp only [Matrix.mulVec, dotProduct, tensorPowerMat_apply, w_proj, Finset.mul_sum]
    have hpart : ∀ y : Fin m → idx,
        (∏ t : Fin m, M (Function.update x 0 i t) (y t)) * w y =
        M i (y 0) * ((∏ t ∈ Finset.univ.erase (0 : Fin m), M (x t) (y t)) * w y) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
      simp only [Function.update_self, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun t ht => ?_
      have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
      simp [ht0]
    simp_rw [hpart]
    have hfib : (∑ j : idx, ∑ y ∈ Finset.univ.filter (fun y : Fin m → idx => y 0 = j),
        M i j * ((∏ t ∈ Finset.univ.erase (0 : Fin m), M (x t) (y t)) * w y)) =
      ∑ j : idx, ∑ y ∈ Finset.univ.filter (fun y : Fin m → idx => y 0 = j),
        M i (y 0) * ((∏ t ∈ Finset.univ.erase (0 : Fin m), M (x t) (y t)) * w y) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (g := fun y : Fin m → idx => y 0)
      (fun _ _ => Finset.mem_univ _)]
  have hC_mem := hslice_mem C wC hwC
  have hD_mem := hslice_mem D wD hwD
  have h_in_bot : slice ∈ (⊥ : Submodule ℂ (idx → ℂ)) := by
    rw [← hdisj]
    exact ⟨hC_mem, hD_mem⟩
  rw [Submodule.mem_bot] at h_in_bot
  have hval := congr_fun h_in_bot (x 0)
  simpa [slice, Function.update_eq_self] using hval

/-- A finite-dimensional binary quantum statistical experiment `(state0, state1)`. -/
structure BinaryExperiment (idx : Type*) [Fintype idx] [DecidableEq idx] where
  state0 : Matrix idx idx ℂ
  state1 : Matrix idx idx ℂ
  h0 : IsQuantumState state0
  h1 : IsQuantumState state1

namespace BinaryExperiment

variable {idx : Type*} [Fintype idx] [DecidableEq idx]

/-- The two hypotheses of `X` have disjoint supports `range(state0) ∩ range(state1) = {0}`. -/
def DisjointSupport (X : BinaryExperiment idx) : Prop :=
  LinearMap.range X.state0.mulVecLin ⊓ LinearMap.range X.state1.mulVecLin = ⊥

/-- The two hypotheses of `X` are non-orthogonal (`Tr(state0 * state1) ≠ 0`). -/
def NonOrthogonal (X : BinaryExperiment idx) : Prop :=
  (X.state0 * X.state1).trace ≠ 0

/-- `n`-fold tensor power `X^{\otimes n}` of a binary quantum experiment. -/
def tensorPower (X : BinaryExperiment idx) (n : ℕ) : BinaryExperiment (Fin n → idx) where
  state0 := tensorPowerMat X.state0 n
  state1 := tensorPowerMat X.state1 n
  h0 := tensorPowerMat_isQuantumState X.h0 n
  h1 := tensorPowerMat_isQuantumState X.h1 n

lemma disjointSupport_tensorPower {X : BinaryExperiment idx}
    (hX : X.DisjointSupport) {m : ℕ} (hm : 1 ≤ m) :
    (X.tensorPower m).DisjointSupport :=
  tensorPowerMat_disjoint_range X.state0 X.state1 hX hm

end BinaryExperiment

/-! ## 5. Unitary Polar Decomposition, Uhlmann Root Fidelity, and Purifications -/

/-- Spectral decomposition formula for `CFC.sqrt` of any positive semidefinite matrix. -/
lemma cfc_sqrt_eq_spectral {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M = (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
      (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
  let hHerm := hM.isHermitian
  let U : Matrix idx idx ℂ := hHerm.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hHerm.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  generalize hB_def :
      U * diagonal (fun i => ((Real.sqrt (hHerm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ = B
  have hB_psd : B.PosSemidef := by
    rw [← hB_def]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have : (0 : ℝ) ≤ Real.sqrt (hHerm.eigenvalues i) := Real.sqrt_nonneg _
    exact_mod_cast this
  have hBB : B * B = M := by
    rw [← hB_def]
    have hassoc : (U * diagonal (fun i => ((Real.sqrt (hHerm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => ((Real.sqrt (hHerm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => ((Real.sqrt (hHerm.eigenvalues i) : ℝ) : ℂ)) *
          diagonal (fun i => ((Real.sqrt (hHerm.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hassoc, Matrix.diagonal_mul_diagonal]
    have hdiag : diagonal (fun i =>
        ((Real.sqrt (hHerm.eigenvalues i) : ℂ) * (Real.sqrt (hHerm.eigenvalues i) : ℂ))) =
        diagonal (Complex.ofReal ∘ hHerm.eigenvalues) := by
      refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
      simp only [Function.comp_apply]
      norm_cast
      exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
    have hspec : M = U * diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * Uᴴ := by
      have h := hHerm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    change U * diagonal (fun i =>
      ((Real.sqrt (hHerm.eigenvalues i) : ℂ) * (Real.sqrt (hHerm.eigenvalues i) : ℂ))) * Uᴴ = M
    rw [hdiag]
    exact hspec.symm
  exact (CFC.sqrt_eq_iff M B hM.nonneg hB_psd.nonneg).mpr hBB

/-- Uhlmann root fidelity `F(P, Q) = Re Tr(√(√P Q √P))` for positive semidefinite matrices. -/
def rootFidelity {idx : Type*} [Fintype idx] [DecidableEq idx]
    (P Q : Matrix idx idx ℂ) : ℝ :=
  (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace.re

lemma rootFidelity_nonneg {idx : Type*} [Fintype idx] [DecidableEq idx]
    (P Q : Matrix idx idx ℂ) : 0 ≤ rootFidelity P Q := by
  unfold rootFidelity
  have hpsd : (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact posSemidef_trace_re_nonneg hpsd

/-- Helper constructing a unitary `W` aligning columns `M *ᵥ b_j` with `σ_j • W_{·, j}` for
an abstract orthonormal eigenbasis `b` of `Mᴴ * M`. -/
private lemma exists_unitary_aligning_eigenbasis {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ)
    (b : OrthonormalBasis idx ℂ (EuclideanSpace ℂ idx))
    (ev : idx → ℝ)
    (hev_nonneg : ∀ i, 0 ≤ ev i)
    (heig : ∀ j, (Mᴴ * M) *ᵥ (b j).ofLp = ((ev j : ℝ) : ℂ) • (b j).ofLp) :
    ∃ W ∈ Matrix.unitaryGroup idx ℂ,
      ∀ r j, (M *ᵥ (b j).ofLp) r = W r j * ((Real.sqrt (ev j) : ℝ) : ℂ) := by
  let σ : idx → ℝ := fun i => Real.sqrt (ev i)
  have : DecidablePred (fun i : idx => σ i ≠ 0) := Classical.decPred _
  have : DecidablePred (fun i : idx => σ i = 0) := Classical.decPred _
  have hσ_sq : ∀ i, σ i * σ i = ev i := fun i => Real.mul_self_sqrt (hev_nonneg i)
  let PosIdx := { i : idx // σ i ≠ 0 }
  let ZeroIdx := { i : idx // σ i = 0 }
  let U_to_E := (WithLp.equiv 2 (idx → ℂ)).symm
  let wPos : PosIdx → EuclideanSpace ℂ idx := fun i =>
    ((1 / σ i.1 : ℝ) : ℂ) • U_to_E (M *ᵥ (b i.1).ofLp)
  have hwPos_ortho : Orthonormal ℂ wPos := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [wPos, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, U_to_E, WithLp.equiv_symm_apply]
    have hMb : (M *ᵥ (b j.1).ofLp) ⬝ᵥ star (M *ᵥ (b i.1).ofLp) =
        star (b i.1).ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ (b j.1).ofLp) := by
      rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [hMb, heig j.1, dotProduct_smul, smul_eq_mul]
    have hb_ij : star (b i.1).ofLp ⬝ᵥ (b j.1).ofLp = if i.1 = j.1 then 1 else 0 := by
      have h := orthonormal_iff_ite.mp b.orthonormal i.1 j.1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      exact h
    rw [hb_ij]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hne : σ i.1 ≠ 0 := i.2
      have hcalc : (1 / σ i.1) * ((1 / σ i.1) * ev i.1) = 1 := by
        rw [← hσ_sq i.1]
        field_simp [hne]
      exact_mod_cast hcalc
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hij']
  let S : Submodule ℂ (EuclideanSpace ℂ idx) := Submodule.span ℂ (Set.range wPos)
  have hS_dim : Module.finrank ℂ S = Fintype.card PosIdx :=
    finrank_span_eq_card hwPos_ortho.linearIndependent
  have hPerp_dim : Module.finrank ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx)) =
      Fintype.card ZeroIdx := by
    have hsum := S.finrank_add_finrank_orthogonal
    have htot : Module.finrank ℂ (EuclideanSpace ℂ idx) = Fintype.card idx :=
      finrank_euclideanSpace
    have hcard : Fintype.card PosIdx + Fintype.card ZeroIdx = Fintype.card idx := by
      have := Fintype.card_congr (Equiv.sumCompl (fun i : idx => σ i ≠ 0))
      simpa [PosIdx, ZeroIdx, Fintype.card_sum] using this
    omega
  let eZero : ZeroIdx ≃ Fin (Module.finrank ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx))) :=
    Fintype.equivOfCardEq (by simp [hPerp_dim])
  let bPerp := stdOrthonormalBasis ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ idx))
  let w : idx → EuclideanSpace ℂ idx := fun i =>
    if h : σ i = 0 then (bPerp (eZero ⟨i, h⟩)).1 else wPos ⟨i, h⟩
  have hw_ortho : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : σ i = 0 <;> by_cases hj : σ j = 0
    · have hwi : w i = (bPerp (eZero ⟨i, hi⟩)).1 := by simp [w, hi]
      have hwj : w j = (bPerp (eZero ⟨j, hj⟩)).1 := by simp [w, hj]
      rw [hwi, hwj]
      have hij_eq : (eZero ⟨i, hi⟩ = eZero ⟨j, hj⟩) ↔ i = j := by
        rw [Equiv.apply_eq_iff_eq, Subtype.ext_iff]
      have h := orthonormal_iff_ite.mp bPerp.orthonormal (eZero ⟨i, hi⟩) (eZero ⟨j, hj⟩)
      change inner ℂ (bPerp (eZero ⟨i, hi⟩)) (bPerp (eZero ⟨j, hj⟩)) = if i = j then 1 else 0
      rw [h]
      by_cases hij : i = j <;> simp [hij_eq, hij]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      have hwi : w i = (bPerp (eZero ⟨i, hi⟩)).1 := by simp [w, hi]
      have hwj : w j = wPos ⟨j, hj⟩ := by simp [w, hj]
      rw [hwi, hwj]
      simp only [hij, ↓reduceIte]
      have hmemS : wPos ⟨j, hj⟩ ∈ S := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have hmemPerp := (bPerp (eZero ⟨i, hi⟩)).2
      exact Submodule.inner_left_of_mem_orthogonal hmemS hmemPerp
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      have hwi : w i = wPos ⟨i, hi⟩ := by simp [w, hi]
      have hwj : w j = (bPerp (eZero ⟨j, hj⟩)).1 := by simp [w, hj]
      rw [hwi, hwj]
      simp only [hij, ↓reduceIte]
      have hmemS : wPos ⟨i, hi⟩ ∈ S := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hmemPerp := (bPerp (eZero ⟨j, hj⟩)).2
      exact Submodule.inner_right_of_mem_orthogonal hmemS hmemPerp
    · have hwi : w i = wPos ⟨i, hi⟩ := by simp [w, hi]
      have hwj : w j = wPos ⟨j, hj⟩ := by simp [w, hj]
      rw [hwi, hwj]
      have h := orthonormal_iff_ite.mp hwPos_ortho ⟨i, hi⟩ ⟨j, hj⟩
      rw [h]
      by_cases hij : i = j
      · subst hij; simp
      · have hneq : (⟨i, hi⟩ : PosIdx) ≠ ⟨j, hj⟩ := fun h' => hij (congr_arg Subtype.val h')
        simp [hneq, hij]
  let W : Matrix idx idx ℂ := Matrix.of fun r c => (w c).ofLp r
  have hW_star_W : Wᴴ * W = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply]
    have h := orthonormal_iff_ite.mp hw_ortho i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  refine ⟨W, Matrix.mem_unitaryGroup_iff'.mpr hW_star_W, fun r j => ?_⟩
  change (M *ᵥ (b j).ofLp) r = (w j).ofLp r * ((σ j : ℝ) : ℂ)
  by_cases hj0 : σ j = 0
  · rw [hj0, Complex.ofReal_zero, mul_zero]
    have hev0 : ev j = 0 := by rw [← hσ_sq j, hj0, mul_zero]
    have hnorm0 : star (M *ᵥ (b j).ofLp) ⬝ᵥ (M *ᵥ (b j).ofLp) = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        heig j, hev0, Complex.ofReal_zero, zero_smul, dotProduct_zero]
    have hvec0 : M *ᵥ (b j).ofLp = 0 := (star_dotProduct_self_eq_zero_iff _).mp hnorm0
    simp [hvec0]
  · have hwj : w j = wPos ⟨j, hj0⟩ := by simp [w, hj0]
    rw [hwj]
    simp only [wPos, U_to_E, WithLp.equiv_symm_apply]
    change (M *ᵥ (b j).ofLp) r = (((1 / σ j : ℝ) : ℂ) * (M *ᵥ (b j).ofLp) r) * (σ j : ℂ)
    have hcancel : ((1 / σ j : ℝ) : ℂ) * (σ j : ℂ) = 1 := by
      norm_cast
      exact one_div_mul_cancel hj0
    calc (M *ᵥ (b j).ofLp) r = 1 * (M *ᵥ (b j).ofLp) r := (one_mul _).symm
      _ = (((1 / σ j : ℝ) : ℂ) * (σ j : ℂ)) * (M *ᵥ (b j).ofLp) r := by rw [hcancel]
      _ = (((1 / σ j : ℝ) : ℂ) * (M *ᵥ (b j).ofLp) r) * (σ j : ℂ) := by ring

private lemma unitaryGroup_conjTranspose_props {idx : Type*} [Fintype idx] [DecidableEq idx]
    {V : Matrix idx idx ℂ} (hV : V ∈ Matrix.unitaryGroup idx ℂ) :
    Vᴴ ∈ Matrix.unitaryGroup idx ℂ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
  have h1 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have h2 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have h3 : Vᴴ ∈ Matrix.unitaryGroup idx ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Vᴴ)ᴴ * Vᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact h1
  exact ⟨h3, h2, h1⟩

private lemma polar_mul_conj_cancel {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M W V D : Matrix idx idx ℂ}
    (hVV : Vᴴ * V = 1) (hVV' : V * Vᴴ = 1) (hMV : M * V = W * D) :
    M = (W * Vᴴ) * (V * D * Vᴴ) := by
  have hRHS : (W * Vᴴ) * (V * D * Vᴴ) = W * D * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hVV, Matrix.one_mul]
  rw [hRHS, ← hMV, Matrix.mul_assoc, hVV', Matrix.mul_one]

/-- Unitary polar decomposition of any square complex matrix `M = U * CFC.sqrt (Mᴴ * M)`
with `U ∈ Matrix.unitaryGroup idx ℂ`. -/
theorem exists_unitary_polar_decomp {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) :
    ∃ U ∈ Matrix.unitaryGroup idx ℂ, M = U * CFC.sqrt (Mᴴ * M) := by
  have hPSD : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨W, hW_mem, hMW⟩ := exists_unitary_aligning_eigenbasis M
    hPSD.isHermitian.eigenvectorBasis hPSD.isHermitian.eigenvalues
    hPSD.eigenvalues_nonneg (fun j => hPSD.isHermitian.mulVec_eigenvectorBasis j)
  obtain ⟨hV_star_mem, hVV, hVV'⟩ :=
    unitaryGroup_conjTranspose_props hPSD.isHermitian.eigenvectorUnitary.2
  have hsqrt := cfc_sqrt_eq_spectral hPSD
  have h_eq_mul_V : M * (hPSD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
      W * diagonal (fun i => ((Real.sqrt (hPSD.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
    ext r j
    have hLHS_col : (M * (hPSD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)) r j =
        (M *ᵥ (hPSD.isHermitian.eigenvectorBasis j).ofLp) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
        hPSD.isHermitian.eigenvectorUnitary_apply]
    rw [hLHS_col, Matrix.mul_diagonal, hMW r j]
  refine ⟨W * (hPSD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ,
    Submonoid.mul_mem _ hW_mem hV_star_mem, ?_⟩
  rw [hsqrt]
  exact polar_mul_conj_cancel hVV hVV' h_eq_mul_V

/-- Factoring any purification `Ψ * Ψᴴ = P` through `CFC.sqrt P`: `Ψ = CFC.sqrt P * V`
for a contraction `V` satisfying `V * Vᴴ ≤ 1`. -/
lemma exists_contraction_of_purification {idx env : Type*}
    [Fintype idx] [DecidableEq idx] [Fintype env]
    {P : Matrix idx idx ℂ} (hP : P.PosSemidef)
    (Ψ : Matrix idx env ℂ) (hΨ : Ψ * Ψᴴ = P) :
    ∃ V : Matrix idx env ℂ, LoewnerLE (V * Vᴴ) 1 ∧ Ψ = CFC.sqrt P * V := by
  have hsqrt := cfc_sqrt_eq_spectral hP
  have hP_spec : P = (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun i => ((hP.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
    have h := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hUU : (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
      (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hP.isHermitian.eigenvectorUnitary.2
  have hUU' : (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) *
      (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hP.isHermitian.eigenvectorUnitary.2
  have hev_nn : ∀ i, 0 ≤ hP.isHermitian.eigenvalues i := hP.eigenvalues_nonneg
  generalize (hP.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = U at hsqrt hP_spec hUU hUU'
  generalize hP.isHermitian.eigenvalues = ev at hsqrt hP_spec hev_nn
  let pinvFn : ℝ → ℝ := fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0
  let projFn : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  let pinv : Matrix idx idx ℂ := U * diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ)) * Uᴴ
  let proj : Matrix idx idx ℂ := U * diagonal (fun i => ((projFn (ev i) : ℝ) : ℂ)) * Uᴴ
  have h_sqrt_pinv : CFC.sqrt P * pinv = proj := by
    rw [hsqrt]
    dsimp only [pinv, proj]
    have hassoc : (U * diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) *
          diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hassoc, Matrix.diagonal_mul_diagonal]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    dsimp only [pinvFn, projFn]
    by_cases hpos : 0 < ev i
    · simp only [hpos, ↓reduceIte]
      have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      exact_mod_cast mul_inv_cancel₀ hne
    · simp [hpos]
  have h_pinv_Herm : pinvᴴ = pinv := by
    dsimp only [pinv]
    have hstar : star (fun i => ((pinvFn (ev i) : ℝ) : ℂ)) =
        fun i => ((pinvFn (ev i) : ℝ) : ℂ) := by
      funext i; simp [RCLike.star_def]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hstar, Matrix.mul_assoc]
  have h_pinv_P_pinv : pinv * P * pinvᴴ = proj := by
    rw [h_pinv_Herm, hP_spec]
    dsimp only [pinv, proj]
    have hassoc : (U * diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ)) *
          diagonal (fun i => ((ev i : ℝ) : ℂ)) *
          diagonal (fun i => ((pinvFn (ev i) : ℝ) : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hassoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    dsimp only [pinvFn, projFn]
    by_cases hpos : 0 < ev i
    · simp only [hpos, ↓reduceIte]
      have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (le_of_lt hpos)
      have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hcalc : (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 := by
        have h1 : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) *
            (Real.sqrt (ev i))⁻¹ = 1 := by
          field_simp [hne]
        rwa [hsq] at h1
      exact_mod_cast hcalc
    · simp [hpos]
  have h_proj_le_one : LoewnerLE proj 1 := by
    rw [LoewnerLE]
    have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
    rw [hone]
    have hsub : U * diagonal (fun _ => (1 : ℂ)) * Uᴴ - proj =
        U * diagonal (fun i => ((1 - projFn (ev i) : ℝ) : ℂ)) * Uᴴ := by
      dsimp only [proj]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    dsimp only [projFn]
    split_ifs <;> norm_num
  have h_proj_Ψ : proj * Ψ = Ψ := by
    suffices hdiff : ((1 - proj) * Ψ) * ((1 - proj) * Ψ)ᴴ = 0 by
      have h0 : (1 - proj) * Ψ = 0 :=
        Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hdiff, Matrix.trace_zero])
      have : Ψ - proj * Ψ = 0 := by simpa [Matrix.sub_mul] using h0
      exact (sub_eq_zero.mp this).symm
    have h1proj_Herm : (1 - proj)ᴴ = 1 - proj := by
      dsimp only [proj]
      have hstar : star (fun i => ((projFn (ev i) : ℝ) : ℂ)) =
          fun i => ((projFn (ev i) : ℝ) : ℂ) := by
        funext i; simp [RCLike.star_def]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hstar, Matrix.mul_assoc]
    calc ((1 - proj) * Ψ) * ((1 - proj) * Ψ)ᴴ
        = (1 - proj) * (Ψ * Ψᴴ) * (1 - proj)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (1 - proj) * P * (1 - proj) := by rw [hΨ, h1proj_Herm]
      _ = 0 := by
          have h1 : (1 - proj) * P = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, hP_spec]
            dsimp only [proj]
            have hassoc : (U * diagonal (fun i => ((projFn (ev i) : ℝ) : ℂ)) * Uᴴ) *
                (U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ) =
                U * (diagonal (fun i => ((projFn (ev i) : ℝ) : ℂ)) *
                  diagonal (fun i => ((ev i : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
            rw [hassoc]
            have hdiag : diagonal (fun i => ((projFn (ev i) : ℝ) : ℂ)) *
                diagonal (fun i => ((ev i : ℝ) : ℂ)) =
                diagonal (fun i => ((ev i : ℝ) : ℂ)) := by
              rw [Matrix.diagonal_mul_diagonal]
              refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
              dsimp only [projFn]
              by_cases hpos : 0 < ev i
              · simp [hpos]
              · have h0 : ev i = 0 := le_antisymm (not_lt.mp hpos) (hev_nn i)
                simp [h0]
            rw [hdiag, sub_self]
          rw [h1, Matrix.zero_mul]
  refine ⟨pinv * Ψ, ?_, ?_⟩
  · have : (pinv * Ψ) * (pinv * Ψ)ᴴ = pinv * P * pinvᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← hΨ]
    rw [this, h_pinv_P_pinv]
    exact h_proj_le_one
  · rw [← Matrix.mul_assoc, h_sqrt_pinv, h_proj_Ψ]

/-- For any rectangular matrix `M : Matrix m n ℂ`, `M * Mᴴ ≤ 1` implies `Mᴴ * M ≤ 1`. -/
lemma contraction_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {M : Matrix m n ℂ} (hM : LoewnerLE (M * Mᴴ) 1) :
    LoewnerLE (Mᴴ * M) 1 := by
  rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : ((1 : Matrix n n ℂ) - Mᴴ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine ⟨hH, fun x => ?_⟩
  rw [Complex.le_def]
  refine ⟨?_, (herm_quad_im_zero hH x).symm⟩
  simp only [Complex.zero_re, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    Complex.sub_re]
  let y := M *ᵥ x
  have hy := hM.re_dotProduct_nonneg y
  change 0 ≤ (star y ⬝ᵥ ((1 - M * Mᴴ) *ᵥ y)).re at hy
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hy
  have h1 : (star y ⬝ᵥ y).re = (star x ⬝ᵥ ((Mᴴ * M) *ᵥ x)).re := by
    have : star y ⬝ᵥ y = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
      dsimp only [y]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [this]
  by_cases hy0 : (star y ⬝ᵥ y).re = 0
  · rw [← h1, hy0, sub_zero]
    have hnn := (Matrix.PosSemidef.one (n := n) (R := ℂ)).re_dotProduct_nonneg x
    simpa [Matrix.one_mulVec] using hnn
  · have hy_nn := (Matrix.PosSemidef.one (n := m) (R := ℂ)).re_dotProduct_nonneg y
    simp only [Matrix.one_mulVec] at hy_nn
    have hy_pos : 0 < (star y ⬝ᵥ y).re := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    have h_eq : star y ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
      dsimp only [y]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    have h_cs_vec : ‖star x ⬝ᵥ (Mᴴ *ᵥ y)‖ ^ 2 ≤
        (star x ⬝ᵥ x).re * (star (Mᴴ *ᵥ y) ⬝ᵥ (Mᴴ *ᵥ y)).re := by
      have h := psd_cauchy_schwarz (Matrix.PosSemidef.one (n := n) (R := ℂ)) (Mᴴ *ᵥ y) x
      simpa [Matrix.one_mulVec, mul_comm] using h
    rw [← h_eq] at h_cs_vec
    have hre : ‖star y ⬝ᵥ y‖ = (star y ⬝ᵥ y).re := by
      have hreal : star y ⬝ᵥ y = ((∑ i : m, ‖y i‖ ^ 2 : ℝ) : ℂ) :=
        star_dotProduct_self_eq_sum_norm_sq y
      have hsum_nn : 0 ≤ ∑ i : m, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hsum_nn, Complex.ofReal_re]
    rw [hre] at h_cs_vec
    have h_rhs : (star (Mᴴ *ᵥ y) ⬝ᵥ (Mᴴ *ᵥ y)).re =
        (star y ⬝ᵥ ((M * Mᴴ) *ᵥ y)).re := by
      have : star (Mᴴ *ᵥ y) ⬝ᵥ (Mᴴ *ᵥ y) = star y ⬝ᵥ ((M * Mᴴ) *ᵥ y) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
      rw [this]
    rw [h_rhs] at h_cs_vec
    have h_le2 : (star y ⬝ᵥ ((M * Mᴴ) *ᵥ y)).re ≤ (star y ⬝ᵥ y).re := by linarith
    have hx_nn := (Matrix.PosSemidef.one (n := n) (R := ℂ)).re_dotProduct_nonneg x
    simp only [Matrix.one_mulVec] at hx_nn
    have h_prod : (star y ⬝ᵥ y).re ^ 2 ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re :=
      le_trans h_cs_vec (mul_le_mul_of_nonneg_left h_le2 hx_nn)
    have h_div : (star y ⬝ᵥ y).re ≤ (star x ⬝ᵥ x).re := by nlinarith
    linarith

/-- Trace inequality for a contraction against a positive semidefinite matrix:
`‖(W * R).trace‖ ≤ R.trace.re` whenever `Wᴴ * W ≤ 1` and `R` is positive semidefinite. -/
lemma norm_trace_contraction_mul_psd_le {idx : Type*} [Fintype idx] [DecidableEq idx]
    {W R : Matrix idx idx ℂ} (hW : LoewnerLE (Wᴴ * W) 1) (hR : R.PosSemidef) :
    ‖(W * R).trace‖ ≤ R.trace.re := by
  let S := CFC.sqrt R
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have hcyc : (W * R).trace = (S * W * S).trace := by
    rw [← hSS, ← Matrix.mul_assoc W S S, Matrix.trace_mul_comm (W * S) S, Matrix.mul_assoc]
  rw [hcyc]
  let A := W * S
  let B := S
  have h_cs : ‖(Bᴴ * A).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
    have h1 : (Bᴴ * A).trace = ∑ p : idx × idx, star (B p.1 p.2) * A p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    have hMat_tr_norm : ∀ X : Matrix idx idx ℂ,
        (Xᴴ * X).trace.re = ∑ p : idx × idx, ‖X p.1 p.2‖ ^ 2 := by
      intro X
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : star (X i j) * X i j = ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, Complex.ofReal_re]
    rw [h1, hMat_tr_norm A, hMat_tr_norm B]
    calc ‖∑ p : idx × idx, star (B p.1 p.2) * A p.1 p.2‖ ^ 2
        ≤ (∑ p : idx × idx, ‖star (B p.1 p.2) * A p.1 p.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ p : idx × idx, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star, mul_comm]
      _ ≤ (∑ p : idx × idx, ‖A p.1 p.2‖ ^ 2) * (∑ p : idx × idx, ‖B p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun p : idx × idx => ‖A p.1 p.2‖) (fun p : idx × idx => ‖B p.1 p.2‖)
  have hB_eq : Bᴴ * A = S * W * S := by
    simp only [B, A, hS_herm.eq, Matrix.mul_assoc]
  have hBB_eq : (Bᴴ * B).trace.re = R.trace.re := by
    simp only [B, hS_herm.eq, hSS]
  have hAA_le : (Aᴴ * A).trace.re ≤ R.trace.re := by
    have hA_eq : Aᴴ * A = S * (Wᴴ * W) * Sᴴ := by
      simp [A, Matrix.conjTranspose_mul, hS_herm.eq, Matrix.mul_assoc]
    have hle := loewnerLE_conjTranspose_mul_mul hW S
    have htr_le := loewnerLE_trace_re hle
    rw [hA_eq]
    simpa [Matrix.mul_one, hS_herm.eq, hSS] using htr_le
  rw [hB_eq, hBB_eq] at h_cs
  have hR_nonneg : 0 ≤ R.trace.re := posSemidef_trace_re_nonneg hR
  have hsq : ‖(S * W * S).trace‖ ^ 2 ≤ R.trace.re ^ 2 := by
    calc ‖(S * W * S).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * R.trace.re := h_cs
      _ ≤ R.trace.re * R.trace.re := mul_le_mul_of_nonneg_right hAA_le hR_nonneg
      _ = R.trace.re ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (S * W * S).trace]

/-- **Uhlmann's Theorem (Upper Bound)**: for any purifications `Ψ_P * Ψ_Pᴴ = P` and
`Ψ_Q * Ψ_Qᴴ = Q`, `‖Tr(Ψ_Pᴴ * Ψ_Q)‖ ≤ F(P, Q)`. -/
theorem uhlmann_purification_le {idx env : Type*}
    [Fintype idx] [DecidableEq idx] [Fintype env] [DecidableEq env]
    {P Q : Matrix idx idx ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (Ψ_P Ψ_Q : Matrix idx env ℂ) (hΨP : Ψ_P * Ψ_Pᴴ = P) (hΨQ : Ψ_Q * Ψ_Qᴴ = Q) :
    ‖(Ψ_Pᴴ * Ψ_Q).trace‖ ≤ rootFidelity P Q := by
  obtain ⟨VP, hVP_le, hΨP_eq⟩ := exists_contraction_of_purification hP Ψ_P hΨP
  obtain ⟨VQ, hVQ_le, hΨQ_eq⟩ := exists_contraction_of_purification hQ Ψ_Q hΨQ
  let SP := CFC.sqrt P
  let SQ := CFC.sqrt Q
  have hSP_herm : SP.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).1
  have hSQ_herm : SQ.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).1
  obtain ⟨U, hU_mem, hpolar⟩ := exists_unitary_polar_decomp (SQ * SP)
  have hMM : (SQ * SP)ᴴ * (SQ * SP) = SP * Q * SP := by
    rw [Matrix.conjTranspose_mul, hSP_herm.eq, hSQ_herm.eq]
    calc (SP * SQ) * (SQ * SP) = SP * (SQ * SQ) * SP := by simp [Matrix.mul_assoc]
      _ = SP * Q * SP := by rw [CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  let R := CFC.sqrt (SP * Q * SP)
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hpolarR : SQ * SP = U * R := by
    dsimp only [R]
    rw [← hMM]
    exact hpolar
  have hpolar' : SP * SQ = R * Uᴴ := by
    have h1 := congr_arg Matrix.conjTranspose hpolarR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSP_herm.eq, hSQ_herm.eq,
      hR_herm.eq] at h1
    exact h1
  have htr_eq : (Ψ_Pᴴ * Ψ_Q).trace = ((Uᴴ * VQ * VPᴴ) * R).trace := by
    rw [hΨP_eq, hΨQ_eq]
    change ((SP * VP)ᴴ * (SQ * VQ)).trace = _
    rw [Matrix.conjTranspose_mul, hSP_herm.eq]
    calc (VPᴴ * SP * (SQ * VQ)).trace
        = ((VPᴴ * (SP * SQ)) * VQ).trace := by simp [Matrix.mul_assoc]
      _ = (VQ * (VPᴴ * (SP * SQ))).trace := Matrix.trace_mul_comm _ VQ
      _ = ((VQ * VPᴴ) * R * Uᴴ).trace := by rw [hpolar']; simp [Matrix.mul_assoc]
      _ = ((Uᴴ * VQ * VPᴴ) * R).trace := by
          rw [Matrix.trace_mul_cycle (VQ * VPᴴ) R Uᴴ]
          simp [Matrix.mul_assoc]
  rw [htr_eq]
  have hW_contr : LoewnerLE ((Uᴴ * VQ * VPᴴ)ᴴ * (Uᴴ * VQ * VPᴴ)) 1 := by
    have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
    have hexp : (Uᴴ * VQ * VPᴴ)ᴴ * (Uᴴ * VQ * VPᴴ) =
        VP * (VQᴴ * VQ) * VPᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc U Uᴴ (VQ * VPᴴ), hUU, Matrix.one_mul]
    rw [hexp]
    have hVQ_dual : LoewnerLE (VQᴴ * VQ) 1 := contraction_conjTranspose_mul_self hVQ_le
    refine loewnerLE_trans (loewnerLE_conjTranspose_mul_mul hVQ_dual VP) ?_
    simpa [Matrix.mul_one] using hVP_le
  exact norm_trace_contraction_mul_psd_le hW_contr hR_psd

/-- **Uhlmann's Theorem (Exact Achievability)**: for any positive semidefinite `P, Q`, there exist
purifications `Ψ_P, Ψ_Q : Matrix idx idx ℂ` such that `Ψ_P * Ψ_Pᴴ = P`, `Ψ_Q * Ψ_Qᴴ = Q`,
and `Tr(Ψ_Pᴴ * Ψ_Q) = F(P, Q)`. -/
theorem uhlmann_exists_optimal_purification {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ∃ Ψ_P Ψ_Q : Matrix idx idx ℂ,
      Ψ_P * Ψ_Pᴴ = P ∧ Ψ_Q * Ψ_Qᴴ = Q ∧
      (Ψ_Pᴴ * Ψ_Q).trace = (rootFidelity P Q : ℂ) := by
  let SP := CFC.sqrt P
  let SQ := CFC.sqrt Q
  have hSP_herm : SP.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).1
  have hSQ_herm : SQ.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).1
  obtain ⟨U, hU_mem, hpolar⟩ := exists_unitary_polar_decomp (SQ * SP)
  have hMM : (SQ * SP)ᴴ * (SQ * SP) = SP * Q * SP := by
    rw [Matrix.conjTranspose_mul, hSP_herm.eq, hSQ_herm.eq]
    calc (SP * SQ) * (SQ * SP) = SP * (SQ * SQ) * SP := by simp [Matrix.mul_assoc]
      _ = SP * Q * SP := by rw [CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  let R := CFC.sqrt (SP * Q * SP)
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hpolarR : SQ * SP = U * R := by
    dsimp only [R]
    rw [← hMM]
    exact hpolar
  have hpolar' : SP * SQ = R * Uᴴ := by
    have h1 := congr_arg Matrix.conjTranspose hpolarR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSP_herm.eq, hSQ_herm.eq,
      hR_herm.eq] at h1
    exact h1
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
  refine ⟨SP, SQ * U, ?_, ?_, ?_⟩
  · rw [hSP_herm.eq]; exact CFC.sqrt_mul_sqrt_self P hP.nonneg
  · rw [Matrix.conjTranspose_mul, hSQ_herm.eq]
    calc (SQ * U) * (Uᴴ * SQ) = SQ * (U * Uᴴ) * SQ := by simp [Matrix.mul_assoc]
      _ = SQ * SQ := by rw [hUU', Matrix.mul_one]
      _ = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  · rw [hSP_herm.eq, ← Matrix.mul_assoc, hpolar', Matrix.mul_assoc, hUU, Matrix.mul_one]
    apply Complex.ext
    · rfl
    · simp [posSemidef_trace_im_zero hR_psd]

/-- Symmetry of Uhlmann root fidelity: `F(P, Q) = F(Q, P)`. -/
theorem rootFidelity_comm {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    rootFidelity P Q = rootFidelity Q P := by
  have h1 : rootFidelity P Q ≤ rootFidelity Q P := by
    obtain ⟨ΨP, ΨQ, h1, h2, htr⟩ := uhlmann_exists_optimal_purification hP hQ
    have hub := uhlmann_purification_le hQ hP ΨQ ΨP h2 h1
    have hconj : (ΨQᴴ * ΨP).trace = star (ΨPᴴ * ΨQ).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp [Matrix.conjTranspose_mul]
    rw [hconj, htr, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (rootFidelity_nonneg P Q)] at hub
    exact hub
  have h2 : rootFidelity Q P ≤ rootFidelity P Q := by
    obtain ⟨ΨQ, ΨP, h1', h2', htr⟩ := uhlmann_exists_optimal_purification hQ hP
    have hub := uhlmann_purification_le hP hQ ΨP ΨQ h2' h1'
    have hconj : (ΨPᴴ * ΨQ).trace = star (ΨQᴴ * ΨP).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp [Matrix.conjTranspose_mul]
    rw [hconj, htr, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (rootFidelity_nonneg Q P)] at hub
    exact hub
  exact le_antisymm h1 h2

/-- **Data Processing Inequality for Root Fidelity**: for any `Φ : CPTPMap idx₁ idx₂` and
any positive semidefinite matrices `P, Q`, `F(P, Q) ≤ F(Φ(P), Φ(Q))`. -/
theorem rootFidelity_cptp_mono {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Φ : CPTPMap idx₁ idx₂) {P Q : Matrix idx₁ idx₁ ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    rootFidelity P Q ≤ rootFidelity (Φ.apply P) (Φ.apply Q) := by
  obtain ⟨ΨP, ΨQ, hΨP, hΨQ, htr⟩ := uhlmann_exists_optimal_purification hP hQ
  let ΦΨP : Matrix idx₂ (Fin Φ.krausLen × idx₁) ℂ :=
    Matrix.of fun a p => (Φ.kraus p.1 * ΨP) a p.2
  let ΦΨQ : Matrix idx₂ (Fin Φ.krausLen × idx₁) ℂ :=
    Matrix.of fun a p => (Φ.kraus p.1 * ΨQ) a p.2
  have hpur_P : ΦΨP * ΦΨPᴴ = Φ.apply P := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change (∑ r : Fin Φ.krausLen, ∑ j : idx₁,
      ΦΨP a (r, j) * star (ΦΨP b (r, j))) =
      (∑ r : Fin Φ.krausLen, Φ.kraus r * P * (Φ.kraus r)ᴴ) a b
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hEq : Φ.kraus r * P * (Φ.kraus r)ᴴ = (Φ.kraus r * ΨP) * (Φ.kraus r * ΨP)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← hΨP]
    rw [hEq, Matrix.mul_apply]
    rfl
  have hpur_Q : ΦΨQ * ΦΨQᴴ = Φ.apply Q := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change (∑ r : Fin Φ.krausLen, ∑ j : idx₁,
      ΦΨQ a (r, j) * star (ΦΨQ b (r, j))) =
      (∑ r : Fin Φ.krausLen, Φ.kraus r * Q * (Φ.kraus r)ᴴ) a b
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hEq : Φ.kraus r * Q * (Φ.kraus r)ᴴ = (Φ.kraus r * ΨQ) * (Φ.kraus r * ΨQ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← hΨQ]
    rw [hEq, Matrix.mul_apply]
    rfl
  have hinner : (ΦΨPᴴ * ΦΨQ).trace = (ΨPᴴ * ΨQ).trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    have hstep : ∀ r : Fin Φ.krausLen, ∀ j : idx₁,
        (ΦΨPᴴ * ΦΨQ) (r, j) (r, j) =
        (ΨPᴴ * ((Φ.kraus r)ᴴ * Φ.kraus r) * ΨQ) j j := by
      intro r j
      have h1 : (ΦΨPᴴ * ΦΨQ) (r, j) (r, j) =
          ((Φ.kraus r * ΨP)ᴴ * (Φ.kraus r * ΨQ)) j j := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ΦΨP, ΦΨQ, Matrix.of_apply]
      rw [h1]
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [Matrix.diag]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hsum : ∑ j : idx₁, ∑ r : Fin Φ.krausLen, (ΨPᴴ * ((Φ.kraus r)ᴴ * Φ.kraus r) * ΨQ) j j =
        ∑ j : idx₁, (ΨPᴴ * (∑ r : Fin Φ.krausLen, (Φ.kraus r)ᴴ * Φ.kraus r) * ΨQ) j j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.sum_apply]
      simp [Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum, Φ.trace_preserving, Matrix.mul_one]
    rfl
  have hub := uhlmann_purification_le (Φ.apply_posSemidef hP) (Φ.apply_posSemidef hQ)
    ΦΨP ΦΨQ hpur_P hpur_Q
  rw [hinner, htr, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg P Q)] at hub
  exact hub

/-- Root fidelity of two rank-one projections `vecProj e` and `vecProj f` equals `‖star e ⬝ᵥ f‖`. -/
theorem rootFidelity_vecProj {idx : Type*} [Fintype idx] [DecidableEq idx]
    (e f : idx → ℂ) :
    rootFidelity (vecProj e) (vecProj f) = ‖star e ⬝ᵥ f‖ := by
  let Ψe : Matrix idx Unit ℂ := Matrix.of fun i _ => e i
  let Ψf : Matrix idx Unit ℂ := Matrix.of fun i _ => f i
  have hΨe : Ψe * Ψeᴴ = vecProj e := by
    ext i j; simp [Ψe, vecProj_apply, Matrix.mul_apply]
  have hΨf : Ψf * Ψfᴴ = vecProj f := by
    ext i j; simp [Ψf, vecProj_apply, Matrix.mul_apply]
  have htr : ‖(Ψeᴴ * Ψf).trace‖ = ‖star e ⬝ᵥ f‖ := by
    have : (Ψeᴴ * Ψf).trace = star e ⬝ᵥ f := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Ψe, Ψf, dotProduct]
    rw [this]
  have hle1 : ‖star e ⬝ᵥ f‖ ≤ rootFidelity (vecProj e) (vecProj f) := by
    rw [← htr]
    exact uhlmann_purification_le (vecProj_posSemidef e) (vecProj_posSemidef f) Ψe Ψf hΨe hΨf
  obtain ⟨Φe, Φf, hΦe, hΦf, hΦtr⟩ :=
    uhlmann_exists_optimal_purification (vecProj_posSemidef e) (vecProj_posSemidef f)
  by_cases he : e = 0
  · subst he
    have hve0 : vecProj (0 : idx → ℂ) = 0 := by ext i j; simp [vecProj_apply]
    have hΦe0 : Φe = 0 :=
      Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hΦe, hve0, Matrix.trace_zero])
    have htr0 : (Φeᴴ * Φf).trace = 0 := by simp [hΦe0]
    have h0 : rootFidelity (vecProj (0 : idx → ℂ)) (vecProj f) = 0 := by
      have hre := congr_arg Complex.re hΦtr
      rw [htr0, Complex.zero_re, Complex.ofReal_re] at hre
      exact hre.symm
    simp [h0]
  · by_cases hf : f = 0
    · subst hf
      have hvf0 : vecProj (0 : idx → ℂ) = 0 := by ext i j; simp [vecProj_apply]
      have hΦf0 : Φf = 0 :=
        Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hΦf, hvf0, Matrix.trace_zero])
      have htr0 : (Φeᴴ * Φf).trace = 0 := by simp [hΦf0]
      have h0 : rootFidelity (vecProj e) (vecProj (0 : idx → ℂ)) = 0 := by
        have hre := congr_arg Complex.re hΦtr
        rw [htr0, Complex.zero_re, Complex.ofReal_re] at hre
        exact hre.symm
      simp [h0]
    · let ne : ℂ := star e ⬝ᵥ e
      let nf : ℂ := star f ⬝ᵥ f
      have hne0 : ne ≠ 0 := (star_dotProduct_self_eq_zero_iff e).not.mpr he
      have hnf0 : nf ≠ 0 := (star_dotProduct_self_eq_zero_iff f).not.mpr hf
      have hne_conj : star ne = ne := by
        dsimp only [ne]
        rw [star_dotProduct_self_eq_sum_norm_sq]
        simp [RCLike.star_def]
      have hnf_conj : star nf = nf := by
        dsimp only [nf]
        rw [star_dotProduct_self_eq_sum_norm_sq]
        simp [RCLike.star_def]
      let Pe : Matrix idx idx ℂ := ne⁻¹ • vecProj e
      let Pf : Matrix idx idx ℂ := nf⁻¹ • vecProj f
      have hvec_sq : ∀ v : idx → ℂ, vecProj v * vecProj v = (star v ⬝ᵥ v) • vecProj v := by
        intro v
        ext i j
        simp only [Matrix.mul_apply, vecProj_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hPe_idemp : (1 - Pe) * vecProj e = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        dsimp only [Pe]
        rw [Matrix.smul_mul, hvec_sq e, smul_smul, inv_mul_cancel₀ hne0, one_smul, sub_self]
      have hPe_herm : (1 - Pe)ᴴ = 1 - Pe := by
        simp [Pe, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          (vecProj_isHermitian e).eq, hne_conj]
      have hPe_Φe : Pe * Φe = Φe := by
        have h0 : ((1 - Pe) * Φe) * ((1 - Pe) * Φe)ᴴ = 0 := by
          calc ((1 - Pe) * Φe) * ((1 - Pe) * Φe)ᴴ
              = (1 - Pe) * (Φe * Φeᴴ) * (1 - Pe)ᴴ := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = ((1 - Pe) * vecProj e) * (1 - Pe) := by
                rw [hΦe, hPe_herm]
            _ = 0 := by rw [hPe_idemp, Matrix.zero_mul]
        have h1 : (1 - Pe) * Φe = 0 :=
          Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [h0, Matrix.trace_zero])
        have : Φe - Pe * Φe = 0 := by simpa [Matrix.sub_mul] using h1
        exact (sub_eq_zero.mp this).symm
      have hPf_idemp : (1 - Pf) * vecProj f = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        dsimp only [Pf]
        rw [Matrix.smul_mul, hvec_sq f, smul_smul, inv_mul_cancel₀ hnf0, one_smul, sub_self]
      have hPf_herm : (1 - Pf)ᴴ = 1 - Pf := by
        simp [Pf, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          (vecProj_isHermitian f).eq, hnf_conj]
      have hPf_Φf : Pf * Φf = Φf := by
        have h0 : ((1 - Pf) * Φf) * ((1 - Pf) * Φf)ᴴ = 0 := by
          calc ((1 - Pf) * Φf) * ((1 - Pf) * Φf)ᴴ
              = (1 - Pf) * (Φf * Φfᴴ) * (1 - Pf)ᴴ := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = ((1 - Pf) * vecProj f) * (1 - Pf) := by
                rw [hΦf, hPf_herm]
            _ = 0 := by rw [hPf_idemp, Matrix.zero_mul]
        have h1 : (1 - Pf) * Φf = 0 :=
          Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [h0, Matrix.trace_zero])
        have : Φf - Pf * Φf = 0 := by simpa [Matrix.sub_mul] using h1
        exact (sub_eq_zero.mp this).symm
      obtain ⟨α, hΦe_rank1⟩ : ∃ α : idx → ℂ, ∀ i r, Φe i r = e i * α r := by
        refine ⟨fun r => ne⁻¹ * ∑ k : idx, star (e k) * Φe k r, fun i r => ?_⟩
        conv_lhs => rw [← hPe_Φe]
        dsimp only [Pe]
        rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
        simp only [vecProj_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      obtain ⟨β, hΦf_rank1⟩ : ∃ β : idx → ℂ, ∀ i r, Φf i r = f i * β r := by
        refine ⟨fun r => nf⁻¹ * ∑ k : idx, star (f k) * Φf k r, fun i r => ?_⟩
        conv_lhs => rw [← hPf_Φf]
        dsimp only [Pf]
        rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
        simp only [vecProj_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hα_norm : ∑ r : idx, ‖α r‖ ^ 2 = 1 := by
        have h1 : (Φe * Φeᴴ).trace = ne * ∑ r : idx, ((‖α r‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            hΦe_rank1, star_mul', RCLike.star_def]
          calc ∑ i : idx, ∑ r : idx, e i * α r * (starRingEnd ℂ (e i) * starRingEnd ℂ (α r))
              = (∑ i : idx, starRingEnd ℂ (e i) * e i) *
                  (∑ r : idx, α r * starRingEnd ℂ (α r)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
            _ = ne * ∑ r : idx, ((‖α r‖ ^ 2 : ℝ) : ℂ) := by
                congr 1
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (Φe * Φeᴴ).trace = ne := by
          rw [hΦe]
          simp only [Matrix.trace, Matrix.diag, vecProj_apply, ne, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h3 : (∑ r : idx, ((‖α r‖ ^ 2 : ℝ) : ℂ)) = 1 := by
          apply mul_left_cancel₀ hne0
          rw [← h1, h2, mul_one]
        exact_mod_cast h3
      have hβ_norm : ∑ r : idx, ‖β r‖ ^ 2 = 1 := by
        have h1 : (Φf * Φfᴴ).trace = nf * ∑ r : idx, ((‖β r‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            hΦf_rank1, star_mul', RCLike.star_def]
          calc ∑ i : idx, ∑ r : idx, f i * β r * (starRingEnd ℂ (f i) * starRingEnd ℂ (β r))
              = (∑ i : idx, starRingEnd ℂ (f i) * f i) *
                  (∑ r : idx, β r * starRingEnd ℂ (β r)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
            _ = nf * ∑ r : idx, ((‖β r‖ ^ 2 : ℝ) : ℂ) := by
                congr 1
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (Φf * Φfᴴ).trace = nf := by
          rw [hΦf]
          simp only [Matrix.trace, Matrix.diag, vecProj_apply, nf, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h3 : (∑ r : idx, ((‖β r‖ ^ 2 : ℝ) : ℂ)) = 1 := by
          apply mul_left_cancel₀ hnf0
          rw [← h1, h2, mul_one]
        exact_mod_cast h3
      have htr_prod : (Φeᴴ * Φf).trace = (star e ⬝ᵥ f) * ∑ r : idx, star (α r) * β r := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          hΦe_rank1, hΦf_rank1, star_mul', dotProduct, Pi.star_apply]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hcs_αβ : ‖∑ r : idx, star (α r) * β r‖ ≤ 1 := by
        have hsq : ‖∑ r : idx, star (α r) * β r‖ ^ 2 ≤ 1 := by
          calc ‖∑ r : idx, star (α r) * β r‖ ^ 2
              ≤ (∑ r : idx, ‖star (α r) * β r‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ = (∑ r : idx, ‖α r‖ * ‖β r‖) ^ 2 := by
                congr 1; refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_star]
            _ ≤ (∑ r : idx, ‖α r‖ ^ 2) * (∑ r : idx, ‖β r‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => ‖α r‖) (fun r => ‖β r‖)
            _ = 1 := by rw [hα_norm, hβ_norm, mul_one]
        nlinarith [norm_nonneg (∑ r : idx, star (α r) * β r)]
      have hle2 : rootFidelity (vecProj e) (vecProj f) ≤ ‖star e ⬝ᵥ f‖ := by
        have hnorm_eq : ‖(Φeᴴ * Φf).trace‖ = rootFidelity (vecProj e) (vecProj f) := by
          rw [hΦtr, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg _ _)]
        rw [← hnorm_eq, htr_prod, norm_mul]
        calc ‖star e ⬝ᵥ f‖ * ‖∑ r : idx, star (α r) * β r‖
            ≤ ‖star e ⬝ᵥ f‖ * 1 := mul_le_mul_of_nonneg_left hcs_αβ (norm_nonneg _)
          _ = ‖star e ⬝ᵥ f‖ := mul_one _
      exact le_antisymm hle2 hle1

/-- Squared root fidelity dominates the Hilbert-Schmidt trace inner product:
`Re Tr(P Q) ≤ F(P, Q)^2` for all positive semidefinite matrices `P, Q`. -/
theorem rootFidelity_sq_ge_trace_mul {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (P * Q).trace.re ≤ (rootFidelity P Q) ^ 2 := by
  let SP := CFC.sqrt P
  have hSP_psd : SP.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hSP_herm : SP.IsHermitian := hSP_psd.isHermitian
  have hSPP : SP * SP = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  let M := SP * Q * SP
  have hM_psd : M.PosSemidef := by
    have hEq : M = SP * Q * SPᴴ := by rw [hSP_herm.eq]
    rw [hEq]
    exact hQ.mul_mul_conjTranspose_same SP
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  let R := CFC.sqrt M
  have htr_PQ : (P * Q).trace.re = M.trace.re := by
    have : (P * Q).trace = M.trace := by
      dsimp only [M]
      rw [← hSPP, Matrix.mul_assoc SP SP Q, Matrix.trace_mul_comm SP (SP * Q),
        Matrix.mul_assoc]
    rw [this]
  have hM_sum : M.trace.re = ∑ i : idx, hM_herm.eigenvalues i := by
    rw [hM_herm.trace_eq_sum_eigenvalues]
    simp
  have hR_sum : rootFidelity P Q = ∑ i : idx, Real.sqrt (hM_herm.eigenvalues i) := by
    change R.trace.re = _
    have hUU : (hM_psd.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
        (hM_psd.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
      Unitary.star_mul_self_of_mem hM_psd.isHermitian.eigenvectorUnitary.2
    have hspec : R = (hM_psd.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) *
        diagonal (fun i => ((Real.sqrt (hM_psd.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        (hM_psd.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ :=
      cfc_sqrt_eq_spectral hM_psd
    generalize (hM_psd.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = U at hUU hspec
    rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp [Matrix.trace, Complex.re_sum]
  rw [htr_PQ, hM_sum, hR_sum]
  have hsq_eq : ∑ i : idx, hM_herm.eigenvalues i =
      ∑ i : idx, (Real.sqrt (hM_herm.eigenvalues i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Real.sq_sqrt (hM_psd.eigenvalues_nonneg i)).symm
  rw [hsq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-! ## 6. Joint-Exponent Envelope and Edge Penalty Kernel -/

/-- Positive part `(t)_+ = max t 0`. -/
def posPart (t : ℝ) : ℝ := max t 0

lemma posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_right t 0

lemma self_le_posPart (t : ℝ) : t ≤ posPart t := le_max_left t 0

lemma posPart_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 :=
  max_eq_right ht

lemma posPart_eq_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t :=
  max_eq_left ht

lemma posPart_scale_le {a x lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hx : 0 ≤ x) :
    posPart (lam * a - x) ≤ lam * posPart (a - x) := by
  unfold posPart
  rw [mul_max_of_nonneg _ _ hlam0, mul_zero]
  refine max_le_max ?_ (le_refl 0)
  linarith [mul_le_of_le_one_left hx hlam1]

lemma posPart_sub_le_add_abs (a z x : ℝ) :
    posPart (a - x) ≤ posPart (z - x) + |a - z| := by
  unfold posPart
  refine max_le ?_ ?_
  · linarith [le_max_left (z - x) 0, le_abs_self (a - z)]
  · linarith [le_max_right (z - x) 0, abs_nonneg (a - z)]

/-- Joint-exponent upper envelope `U(x, y) = sup_{w ∈ [0, 1]^2} (g(w) - w_1 x - w_2 y)`. -/
def jointExponentEnvelope (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 ∧ w.2 ∈ Set.Icc 0 1 ∧
    v = g w - w.1 * x - w.2 * y }

/-- Bipartite edge penalty kernel `H_{a, b, r}(x, y) = (a - x)_+ + (b - y)_+ + r U_Y(a/r, b/r)`. -/
def edgePenaltyKernel (uY : ℝ → ℝ → ℝ) (a b r x y : ℝ) : ℝ :=
  posPart (a - x) + posPart (b - y) + r * uY (a / r) (b / r)

lemma jointExponentEnvelope_bddAbove {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    (x y : ℝ) :
    BddAbove { v : ℝ | ∃ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 ∧ w.2 ∈ Set.Icc 0 1 ∧
      v = g w - w.1 * x - w.2 * y } := by
  rcases hg_bdd with ⟨M, hM⟩
  refine ⟨M + |x| + |y|, ?_⟩
  rintro v ⟨w, hw1, hw2, rfl⟩
  have hg_le := hM w hw1 hw2
  have hx_le : -(w.1 * x) ≤ |x| := by
    calc -(w.1 * x) ≤ |w.1 * x| := neg_le_abs _
      _ = |w.1| * |x| := abs_mul _ _
      _ = w.1 * |x| := by rw [abs_of_nonneg hw1.1]
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hw1.2 (abs_nonneg x)
      _ = |x| := one_mul _
  have hy_le : -(w.2 * y) ≤ |y| := by
    calc -(w.2 * y) ≤ |w.2 * y| := neg_le_abs _
      _ = |w.2| * |y| := abs_mul _ _
      _ = w.2 * |y| := by rw [abs_of_nonneg hw2.1]
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hw2.2 (abs_nonneg y)
      _ = |y| := one_mul _
  linarith

lemma le_jointExponentEnvelope_of_mem {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    {w : ℝ × ℝ} (hw1 : w.1 ∈ Set.Icc 0 1) (hw2 : w.2 ∈ Set.Icc 0 1) (x y : ℝ) :
    g w - w.1 * x - w.2 * y ≤ jointExponentEnvelope g x y :=
  le_csSup (jointExponentEnvelope_bddAbove hg_bdd x y) ⟨w, hw1, hw2, rfl⟩

lemma jointExponentEnvelope_le_iff {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    (x y C : ℝ) :
    jointExponentEnvelope g x y ≤ C ↔
      ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 →
        g w - w.1 * x - w.2 * y ≤ C := by
  have hne : { v : ℝ | ∃ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 ∧ w.2 ∈ Set.Icc 0 1 ∧
      v = g w - w.1 * x - w.2 * y }.Nonempty :=
    ⟨g (0, 0) - 0 * x - 0 * y, (0, 0), ⟨le_refl 0, zero_le_one⟩, ⟨le_refl 0, zero_le_one⟩, rfl⟩
  rw [jointExponentEnvelope, csSup_le_iff (jointExponentEnvelope_bddAbove hg_bdd x y) hne]
  constructor
  · intro h w hw1 hw2
    exact h _ ⟨w, hw1, hw2, rfl⟩
  · rintro h v ⟨w, hw1, hw2, rfl⟩
    exact h w hw1 hw2

lemma jointExponentEnvelope_ge_at_zero {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    (x y : ℝ) :
    g (0, 0) ≤ jointExponentEnvelope g x y := by
  have h := le_jointExponentEnvelope_of_mem hg_bdd
    (w := (0, 0)) ⟨le_refl 0, zero_le_one⟩ ⟨le_refl 0, zero_le_one⟩ x y
  simpa using h

end BlockDiagMemory
