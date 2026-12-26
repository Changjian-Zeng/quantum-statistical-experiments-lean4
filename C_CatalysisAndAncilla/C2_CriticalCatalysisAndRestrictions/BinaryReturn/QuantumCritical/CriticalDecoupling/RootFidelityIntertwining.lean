module

public import QuantumCritical.MatrixCalculus

/-!
# Root-Fidelity Equality Kraus Intertwining Master Rigidity Lemma (`RootFidelityIntertwining.lean`)

This module formalizes the core 5-step pure-trace algebraic rigidity mechanism of BinaryCatalysis:
1. **Root-Fidelity Monotonicity & Equality Kraus Intertwining (`kraus_intertwining_of_rootFidelity_eq`)**:
   For positive definite operators `ρ₁, M_E ≻ 0` and `M_T ≻ 0` with `M_E ρ₁ M_E = ρ₀` and
   `M_T σ₁ M_T = σ₀`, any physical CPTP channel `Φ = {K_k}` mapping `ρ₀ ↦ σ₀` and `ρ₁ ↦ σ₁`
   satisfies the exact Hilbert–Schmidt trace identity:
   `∑ k, Tr(ρ₁ (M_T K_k - K_k M_E)ᴴ M_T⁻¹ (M_T K_k - K_k M_E)) = 2 Tr(σ₁ M_T) - 2 Tr(ρ₁ M_E)`.
   Consequently, `Re Tr(ρ₁ M_E) ≤ Re Tr(σ₁ M_T)`, and equality forces strict Kraus intertwining
   `M_T * K_k = K_k * M_E` for every Kraus operator `K_k`!
2. **Uniqueness of the Riccati Operator & Commutant Inheritance (`riccati_unique`,
   `commute_riccati_of_commute_pair`)**:
   Applying monotonicity and equality to `CPTPMap.id` proves uniqueness of `M ≻ 0` solving
   `M ρ₁ M = ρ₀`, and proves that any operator commuting with both states `(ρ₀, ρ₁)` necessarily
   commutes with `M`.
3. **Corollary 1 (`zero_block_preserved_of_intertwining`)**:
   Projections intertwining with `K_k` (such as eigenspace projections of `M_E, M_T`) strictly
   preserve zero blocks: `P_E ρ₁ Q_E = 0 ⟹ P_T σ₁ Q_T = 0`.
4. **Corollary 2 (`moment_pow_preserved_of_intertwining`, `faithful_catalytic_moment_cancel`)**:
   Every natural-number moment `Tr(σ₁ M_T^p) = Tr(ρ₁ M_E^p)` (`p ∈ ℕ`) is preserved under
   equal-root-fidelity CPTP maps, yielding strict multiplicative and `n`-th power cancellation
   across any finite-dimensional faithful quantum catalyst `K`!
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Pure-Trace 5-Step Hilbert–Schmidt Square Identity & Kraus Intertwining -/

/-- Exact 5-step pure-trace algebraic identity for root-fidelity defect! -/
theorem rootFidelity_hs_trace_identity {d₁ d₂ : ℕ}
    {ρ₀ ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {σ₀ σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hME : M_E.IsHermitian) (hMT : IsPD M_T)
    (hEqE : M_E * ρ₁ * M_E = ρ₀) (hEqT : M_T * σ₁ * M_T = σ₀)
    (Φ : CPTPMap d₁ d₂) (hΦ₀ : Φ.apply ρ₀ = σ₀) (hΦ₁ : Φ.apply ρ₁ = σ₁) :
    (∑ k : Fin Φ.r,
      Matrix.trace (ρ₁ * (M_T * Φ.K k - Φ.K k * M_E)ᴴ *
        matPow hMT.1 (-1) * (M_T * Φ.K k - Φ.K k * M_E))) =
    (2 : ℂ) * Matrix.trace (σ₁ * M_T) - (2 : ℂ) * Matrix.trace (ρ₁ * M_E) := by
  let N_T := matPow hMT.1 (-1)
  have hN_left : N_T * M_T = 1 := matPow_inv_mul_self hMT
  have hN_right : M_T * N_T = 1 := self_mul_matPow_inv hMT
  have hterm : ∀ k : Fin Φ.r,
      Matrix.trace (ρ₁ * (M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T * (M_T * Φ.K k - Φ.K k * M_E)) =
      Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * M_T) +
      Matrix.trace (Φ.K k * ρ₀ * (Φ.K k)ᴴ * N_T) -
      Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * M_E) -
      Matrix.trace (ρ₁ * M_E * ((Φ.K k)ᴴ * Φ.K k)) := by
    intro k
    have hDstar : (M_T * Φ.K k - Φ.K k * M_E)ᴴ = (Φ.K k)ᴴ * M_T - M_E * (Φ.K k)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hMT.1.eq, hME.eq]
    rw [hDstar]
    -- Expand into 4 terms:
    have hexp : ρ₁ * ((Φ.K k)ᴴ * M_T - M_E * (Φ.K k)ᴴ) * N_T * (M_T * Φ.K k - Φ.K k * M_E) =
        ρ₁ * (Φ.K k)ᴴ * (M_T * N_T) * M_T * Φ.K k -
        ρ₁ * (Φ.K k)ᴴ * (M_T * N_T) * Φ.K k * M_E -
        ρ₁ * M_E * (Φ.K k)ᴴ * (N_T * M_T) * Φ.K k +
        ρ₁ * M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hexp, hN_right, hN_left]
    simp only [Matrix.mul_one, trace_add, trace_sub]
    have t1 : Matrix.trace (ρ₁ * (Φ.K k)ᴴ * M_T * Φ.K k) =
        Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * M_T) := by
      calc Matrix.trace (ρ₁ * (Φ.K k)ᴴ * M_T * Φ.K k)
          = Matrix.trace ((ρ₁ * (Φ.K k)ᴴ * M_T) * Φ.K k) := rfl
        _ = Matrix.trace (Φ.K k * (ρ₁ * (Φ.K k)ᴴ * M_T)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * M_T) := by simp only [Matrix.mul_assoc]
    have t2 : Matrix.trace (ρ₁ * (Φ.K k)ᴴ * Φ.K k * M_E) =
        Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * M_E) := by
      simp only [Matrix.mul_assoc]
    have t3 : Matrix.trace (ρ₁ * M_E * (Φ.K k)ᴴ * Φ.K k) =
        Matrix.trace (ρ₁ * M_E * ((Φ.K k)ᴴ * Φ.K k)) := by
      simp only [Matrix.mul_assoc]
    have t4 : Matrix.trace (ρ₁ * M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E) =
        Matrix.trace (Φ.K k * ρ₀ * (Φ.K k)ᴴ * N_T) := by
      calc Matrix.trace ((ρ₁ * M_E * (Φ.K k)ᴴ * N_T * Φ.K k) * M_E)
          = Matrix.trace (M_E * (ρ₁ * M_E * (Φ.K k)ᴴ * N_T * Φ.K k)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((M_E * ρ₁ * M_E * (Φ.K k)ᴴ * N_T) * Φ.K k) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Φ.K k * (ρ₀ * (Φ.K k)ᴴ * N_T)) := by
            rw [hEqE]; exact Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Φ.K k * ρ₀ * (Φ.K k)ᴴ * N_T) := by simp only [Matrix.mul_assoc]
    rw [t1, t2, t3, t4]
    ring
  have hsum_eq : (∑ k : Fin Φ.r,
      Matrix.trace (ρ₁ * (M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T * (M_T * Φ.K k - Φ.K k * M_E))) =
      ∑ k : Fin Φ.r,
        (Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * M_T) +
         Matrix.trace (Φ.K k * ρ₀ * (Φ.K k)ᴴ * N_T) -
         Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * M_E) -
         Matrix.trace (ρ₁ * M_E * ((Φ.K k)ᴴ * Φ.K k))) :=
    Finset.sum_congr rfl fun k _ => hterm k
  change (∑ k : Fin Φ.r,
    Matrix.trace (ρ₁ * (M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T * (M_T * Φ.K k - Φ.K k * M_E))) = _
  rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin Φ.r, Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * M_T)) =
      Matrix.trace (σ₁ * M_T) := by
    rw [← trace_sum, ← Finset.sum_mul]
    change Matrix.trace (Φ.apply ρ₁ * M_T) = Matrix.trace (σ₁ * M_T)
    rw [hΦ₁]
  have s2 : (∑ k : Fin Φ.r, Matrix.trace (Φ.K k * ρ₀ * (Φ.K k)ᴴ * N_T)) =
      Matrix.trace (σ₁ * M_T) := by
    rw [← trace_sum, ← Finset.sum_mul]
    change Matrix.trace (Φ.apply ρ₀ * N_T) = Matrix.trace (σ₁ * M_T)
    rw [hΦ₀, ← hEqT, Matrix.trace_mul_comm (M_T * σ₁ * M_T) N_T]
    have : N_T * (M_T * σ₁ * M_T) = (N_T * M_T) * (σ₁ * M_T) := by simp only [Matrix.mul_assoc]
    rw [this, hN_left, Matrix.one_mul]
  have s3 : (∑ k : Fin Φ.r, Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * M_E)) =
      Matrix.trace (ρ₁ * M_E) := by
    rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, Φ.trace_preserving, Matrix.mul_one]
  have s4 : (∑ k : Fin Φ.r, Matrix.trace (ρ₁ * M_E * ((Φ.K k)ᴴ * Φ.K k))) =
      Matrix.trace (ρ₁ * M_E) := by
    rw [← trace_sum, ← Finset.mul_sum, Φ.trace_preserving, Matrix.mul_one]
  rw [s1, s2, s3, s4]
  ring

/-- Helper: for `A ≻ 0`, `B ≻ 0`, and rectangular `D`, `Re Tr(A * Dᴴ * B * D) ≥ 0`
    and vanishes if and only if `D = 0`. -/
lemma trace_weighted_hs_nonneg_and_eq_zero_iff {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : IsPD A) (hB : IsPD B) (D : Matrix (Fin d₂) (Fin d₁) ℂ) :
    0 ≤ (Matrix.trace (A * Dᴴ * B * D)).re ∧
      ((Matrix.trace (A * Dᴴ * B * D)).re = 0 ↔ D = 0) := by
  let Sa := matPow hA.1 (1 / 2)
  let Sb := matPow hB.1 (1 / 2)
  have hSaH : Sa.IsHermitian := isHermitian_matPow hA.1 _
  have hSbH : Sb.IsHermitian := isHermitian_matPow hB.1 _
  let Z := Sb * D * Sa
  have htr : Matrix.trace (A * Dᴴ * B * D) = Matrix.trace (Zᴴ * Z) := by
    have hA2 : A = Sa * Sa := (matPow_half_sq hA).symm
    have hB2 : B = Sb * Sb := (matPow_half_sq hB).symm
    have hZstar : Zᴴ = Sa * Dᴴ * Sb := by
      simp only [Z, conjTranspose_mul, hSaH.eq, hSbH.eq, Matrix.mul_assoc]
    calc Matrix.trace (A * Dᴴ * B * D)
        = Matrix.trace (Sa * (Sa * Dᴴ * Sb * Sb * D)) := by
          rw [hA2, hB2]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Sa * Dᴴ * Sb * Sb * D) * Sa) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Zᴴ * Z) := by
          rw [hZstar]; simp only [Z, Matrix.mul_assoc]
  have hre : (Matrix.trace (Zᴴ * Z)).re =
      ∑ j : Fin d₁, ∑ i : Fin d₂, Complex.normSq (Z i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, RCLike.star_def]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [htr, hre]
  have hnonneg : 0 ≤ ∑ j : Fin d₁, ∑ i : Fin d₂, Complex.normSq (Z i j) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  refine ⟨hnonneg, ⟨fun h0 => ?_, fun hD => by subst hD; simp [Z]⟩⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (Z i j))).mp h0
  have hZ0 : Z = 0 := by
    ext i j
    have hj := hall j (Finset.mem_univ j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
      Complex.normSq_nonneg (Z i' j))).mp hj i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  calc D = (matPow hB.1 (-(1 / 2)) * Sb) * D * (Sa * matPow hA.1 (-(1 / 2))) := by
        rw [matPow_neg_mul_self hB (1 / 2), self_mul_matPow_neg hA (1 / 2),
          Matrix.one_mul, Matrix.mul_one]
    _ = matPow hB.1 (-(1 / 2)) * Z * matPow hA.1 (-(1 / 2)) := by
        simp only [Z, Matrix.mul_assoc]
    _ = 0 := by rw [hZ0, Matrix.mul_zero, Matrix.zero_mul]

/-- Monotonicity (data processing inequality) of root fidelity under any physical CPTP channel! -/
theorem rootFidelity_le_of_cptp {d₁ d₂ : ℕ}
    {ρ₀ ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {σ₀ σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : IsPD ρ₁) (hME : M_E.IsHermitian) (hMT : IsPD M_T)
    (hEqE : M_E * ρ₁ * M_E = ρ₀) (hEqT : M_T * σ₁ * M_T = σ₀)
    (Φ : CPTPMap d₁ d₂) (hΦ₀ : Φ.apply ρ₀ = σ₀) (hΦ₁ : Φ.apply ρ₁ = σ₁) :
    (Matrix.trace (ρ₁ * M_E)).re ≤ (Matrix.trace (σ₁ * M_T)).re := by
  have hid := congrArg Complex.re
    (rootFidelity_hs_trace_identity hME hMT hEqE hEqT Φ hΦ₀ hΦ₁)
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hid
  have hsum_nonneg : 0 ≤ ∑ k : Fin Φ.r,
      (Matrix.trace (ρ₁ * (M_T * Φ.K k - Φ.K k * M_E)ᴴ *
        matPow hMT.1 (-1) * (M_T * Φ.K k - Φ.K k * M_E))).re :=
    Finset.sum_nonneg fun k _ =>
      (trace_weighted_hs_nonneg_and_eq_zero_iff hρ₁ (isPD_matPow hMT (-1)) _).1
  linarith

/-- **Root-Fidelity Equality Kraus Intertwining Master Rigidity Theorem**:
    Whenever `Re Tr(σ₁ M_T) = Re Tr(ρ₁ M_E)`, every Kraus operator `K_k` of `Φ` strictly
    intertwines `M_E` and `M_T`: `M_T * Φ.K k = Φ.K k * M_E`! -/
theorem kraus_intertwining_of_rootFidelity_eq {d₁ d₂ : ℕ}
    {ρ₀ ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {σ₀ σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : IsPD ρ₁) (hME : M_E.IsHermitian) (hMT : IsPD M_T)
    (hEqE : M_E * ρ₁ * M_E = ρ₀) (hEqT : M_T * σ₁ * M_T = σ₀)
    (Φ : CPTPMap d₁ d₂) (hΦ₀ : Φ.apply ρ₀ = σ₀) (hΦ₁ : Φ.apply ρ₁ = σ₁)
    (hFidEq : (Matrix.trace (σ₁ * M_T)).re = (Matrix.trace (ρ₁ * M_E)).re) :
    ∀ k : Fin Φ.r, M_T * Φ.K k = Φ.K k * M_E := by
  have hid := congrArg Complex.re
    (rootFidelity_hs_trace_identity hME hMT hEqE hEqT Φ hΦ₀ hΦ₁)
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hFidEq, sub_self] at hid
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    (trace_weighted_hs_nonneg_and_eq_zero_iff hρ₁ (isPD_matPow hMT (-1)) _).1)).mp hid
  intro k
  have hk := (trace_weighted_hs_nonneg_and_eq_zero_iff hρ₁ (isPD_matPow hMT (-1)) _).2.mp
    (hall k (Finset.mem_univ k))
  exact sub_eq_zero.mp hk

/-! ## 2. Uniqueness of Riccati Operator & Commutant Inheritance -/

/-- Uniqueness of the positive-definite Riccati operator `M ≻ 0` solving `M ρ₁ M = ρ₀`:
    proved directly by applying `rootFidelity_le_of_cptp` and `kraus_intertwining_of_rootFidelity_eq`
    to `CPTPMap.id`! -/
theorem riccati_unique {d : ℕ} {ρ₀ ρ₁ M₁ M₂ : Matrix (Fin d) (Fin d) ℂ}
    (hρ₁ : IsPD ρ₁) (hM₁ : IsPD M₁) (hM₂ : IsPD M₂)
    (hEq₁ : M₁ * ρ₁ * M₁ = ρ₀) (hEq₂ : M₂ * ρ₁ * M₂ = ρ₀) :
    M₁ = M₂ := by
  have hle1 : (Matrix.trace (ρ₁ * M₁)).re ≤ (Matrix.trace (ρ₁ * M₂)).re :=
    rootFidelity_le_of_cptp hρ₁ hM₁.1 hM₂ hEq₁ hEq₂ (CPTPMap.id d)
      (CPTPMap.id_apply ρ₀) (CPTPMap.id_apply ρ₁)
  have hle2 : (Matrix.trace (ρ₁ * M₂)).re ≤ (Matrix.trace (ρ₁ * M₁)).re :=
    rootFidelity_le_of_cptp hρ₁ hM₂.1 hM₁ hEq₂ hEq₁ (CPTPMap.id d)
      (CPTPMap.id_apply ρ₀) (CPTPMap.id_apply ρ₁)
  have heq : (Matrix.trace (ρ₁ * M₂)).re = (Matrix.trace (ρ₁ * M₁)).re := le_antisymm hle2 hle1
  have hinter := kraus_intertwining_of_rootFidelity_eq hρ₁ hM₁.1 hM₂ hEq₁ hEq₂
    (CPTPMap.id d) (CPTPMap.id_apply ρ₀) (CPTPMap.id_apply ρ₁) heq ⟨0, Nat.zero_lt_one⟩
  change M₂ * 1 = 1 * M₁ at hinter
  simpa using hinter.symm

/-- Any matrix `A` commuting with Hermitian `ρ₀` and `ρ₁ ≻ 0` automatically commutes with
    the positive-definite Riccati operator `M ≻ 0` solving `M ρ₁ M = ρ₀`! -/
theorem commute_riccati_of_commute_pair {d : ℕ}
    {ρ₀ ρ₁ M : Matrix (Fin d) (Fin d) ℂ}
    (hρ₀H : ρ₀.IsHermitian) (hρ₁ : IsPD ρ₁) (hM : IsPD M) (hEq : M * ρ₁ * M = ρ₀)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA₀ : A * ρ₀ = ρ₀ * A) (hA₁ : A * ρ₁ = ρ₁ * A) :
    A * M = M * A := by
  -- Helper: any Hermitian `H` commuting with `ρ₀, ρ₁` commutes with `M`
  have hHerm : ∀ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian →
      H * ρ₀ = ρ₀ * H → H * ρ₁ = ρ₁ * H → H * M = M * H := by
    intro H hH hH₀ hH₁
    -- Every involution `S_i = matCFC hH (fun x => if x = λ_i then -1 else 1)` commutes with `M`,
    -- and even simpler: on the finite spectrum `Finset.image hH.eigenvalues Finset.univ`,
    -- `H = ∑ μ ∈ S, μ • matCFC hH (fun x => if x = μ then 1 else 0)`!
    let S := Finset.image hH.eigenvalues Finset.univ
    have hinv_comm : ∀ μ : ℝ,
        matCFC hH (fun x => if x = μ then (-1 : ℝ) else 1) * M =
        M * matCFC hH (fun x => if x = μ then (-1 : ℝ) else 1) := by
      intro μ
      let W := matCFC hH (fun x => if x = μ then (-1 : ℝ) else 1)
      have hWH : W.IsHermitian := isHermitian_matCFC hH _
      have hW2 : W * W = 1 := by
        dsimp only [W]
        rw [matCFC_mul]
        have h1 : matCFC hH (fun x => (if x = μ then (-1 : ℝ) else 1) * (if x = μ then (-1 : ℝ) else 1)) =
            matCFC hH (fun _ => 1) := by
          unfold matCFC; congr 2; ext i j
          by_cases hij : i = j
          · subst hij; by_cases hμ : hH.eigenvalues i = μ <;> simp [hμ]
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [h1, matCFC_const_one]
      have hW₀ : W * ρ₀ = ρ₀ * W := matCFC_commute hH ρ₀ hH₀ _
      have hW₁ : W * ρ₁ = ρ₁ * W := matCFC_commute hH ρ₁ hH₁ _
      have hWMW_pd : IsPD (W * M * W) := isPD_conj_hermitian_inv hWH hW2 hM
      have hWMW_eq : (W * M * W) * ρ₁ * (W * M * W) = ρ₀ := by
        calc (W * M * W) * ρ₁ * (W * M * W)
            = W * M * (W * ρ₁) * W * M * W := by simp only [Matrix.mul_assoc]
          _ = W * M * ρ₁ * (W * W) * M * W := by rw [hW₁]; simp only [Matrix.mul_assoc]
          _ = W * (M * ρ₁ * M) * W := by rw [hW2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (W * ρ₀) * W := by rw [hEq]
          _ = ρ₀ * (W * W) := by rw [hW₀, Matrix.mul_assoc]
          _ = ρ₀ := by rw [hW2, Matrix.mul_one]
      have huniq : M = W * M * W := riccati_unique hρ₁ hM hWMW_pd hEq hWMW_eq
      calc W * M = W * (W * M * W) := by nth_rw 1 [huniq]
        _ = (W * W) * M * W := by simp only [Matrix.mul_assoc]
        _ = M * W := by rw [hW2, Matrix.one_mul]
    have hproj_comm : ∀ μ : ℝ,
        matCFC hH (fun x => if x = μ then (1 : ℝ) else 0) * M =
        M * matCFC hH (fun x => if x = μ then (1 : ℝ) else 0) := by
      intro μ
      have hP : matCFC hH (fun x => if x = μ then (1 : ℝ) else 0) =
          ((1 / 2 : ℂ)) • (1 - matCFC hH (fun x => if x = μ then (-1 : ℝ) else 1)) := by
        rw [← matCFC_const_one hH]
        unfold matCFC
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
        have hsmul : ((1 / 2 : ℂ)) •
            (U * (Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) -
             Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (-1 : ℝ) else 1 : ℝ) : ℂ))) * Uᴴ) =
            U * (((1 / 2 : ℂ)) • (Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) -
             Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (-1 : ℝ) else 1 : ℝ) : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
        change U * _ * Uᴴ = ((1 / 2 : ℂ)) • (U * _ * Uᴴ)
        rw [hsmul]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hμ : hH.eigenvalues i = μ
          · simp [hμ]; norm_num
          · simp [hμ]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hinv_comm μ]
    have hH_sum : H = ∑ μ ∈ S, ((μ : ℝ) : ℂ) • matCFC hH (fun x => if x = μ then (1 : ℝ) else 0) := by
      conv_lhs => rw [← matCFC_id hH]
      unfold matCFC
      let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
      have hterm_smul : ∀ μ : ℝ, ((μ : ℝ) : ℂ) •
          (U * Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ) =
          U * (((μ : ℝ) : ℂ) •
            Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ))) * Uᴴ :=
        fun _ => by simp only [Matrix.mul_smul, Matrix.smul_mul]
      change U * _ * Uᴴ = ∑ μ ∈ S, ((μ : ℝ) : ℂ) • (U * _ * Uᴴ)
      have hpull : (∑ μ ∈ S, ((μ : ℝ) : ℂ) •
          (U * Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ)) =
          U * (∑ μ ∈ S, ((μ : ℝ) : ℂ) •
            Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ))) * Uᴴ := by
        rw [Finset.sum_congr rfl (fun μ _ => hterm_smul μ), ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hpull]
      congr 2
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq]
        rw [Finset.sum_eq_single (hH.eigenvalues i)]
        · simp
        · intro μ _ hμ; simp [hμ.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hH_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hproj_comm μ]
  -- Decompose general `A = H₁ + I • H₂` into Hermitian and skew-Hermitian parts
  have hAstar₀ : Aᴴ * ρ₀ = ρ₀ * Aᴴ := by
    have h := congrArg conjTranspose hA₀
    simpa [conjTranspose_mul, hρ₀H.eq] using h.symm
  have hAstar₁ : Aᴴ * ρ₁ = ρ₁ * Aᴴ := by
    have h := congrArg conjTranspose hA₁
    simpa [conjTranspose_mul, hρ₁.1.eq] using h.symm
  let H₁ : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℂ)) • (A + Aᴴ)
  let H₂ : Matrix (Fin d) (Fin d) ℂ := ((-Complex.I / 2 : ℂ)) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp only [H₁, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', RCLike.star_def, map_add, starRingEnd_self_apply, map_div₀, map_one, map_ofNat]
    ring
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', RCLike.star_def, map_sub, starRingEnd_self_apply, map_div₀, map_neg, map_ofNat,
      Complex.conj_I]
    ring
  have hH₁_0 : H₁ * ρ₀ = ρ₀ * H₁ := by
    simp only [H₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA₀, hAstar₀]
  have hH₁_1 : H₁ * ρ₁ = ρ₁ * H₁ := by
    simp only [H₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA₁, hAstar₁]
  have hH₂_0 : H₂ * ρ₀ = ρ₀ * H₂ := by
    simp only [H₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA₀, hAstar₀]
  have hH₂_1 : H₂ * ρ₁ = ρ₁ * H₂ := by
    simp only [H₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA₁, hAstar₁]
  have hA_decomp : A = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
    calc A i j = (1 / 2 : ℂ) * (A i j + (Aᴴ) i j) + (1 / 2 : ℂ) * (A i j - (Aᴴ) i j) := by ring
      _ = (1 / 2 : ℂ) * (A i j + (Aᴴ) i j) + Complex.I * ((-Complex.I / 2) * (A i j - (Aᴴ) i j)) := by
          rw [← mul_assoc, hI2]
  have c1 : H₁ * M = M * H₁ := hHerm H₁ hH₁ hH₁_0 hH₁_1
  have c2 : H₂ * M = M * H₂ := hHerm H₂ hH₂ hH₂_0 hH₂_1
  calc A * M
      = H₁ * M + (Complex.I • H₂) * M := by rw [hA_decomp, Matrix.add_mul]
    _ = H₁ * M + Complex.I • (H₂ * M) := by rw [Matrix.smul_mul Complex.I H₂ M]
    _ = M * H₁ + Complex.I • (M * H₂) := by rw [c1, c2]
    _ = M * H₁ + M * (Complex.I • H₂) := by rw [Matrix.mul_smul M Complex.I H₂]
    _ = M * A := by rw [← Matrix.mul_add, ← hA_decomp]

/-! ## 3. Corollary 1: Zero-Block Preservation Across Intertwined Projections -/

/-- **Corollary 1 (Zero-Block Preservation)**:
    If Hermitian projections `P_E, Q_E` and `P_T, Q_T` intertwine every Kraus operator of `Φ`
    (`P_T * K_k = K_k * P_E` and `Q_T * K_k = K_k * Q_E`), and `Φ(ρ₁) = σ₁`,
    then `P_E * ρ₁ * Q_E = 0` forces `P_T * σ₁ * Q_T = 0`! -/
theorem zero_block_preserved_of_intertwining {d₁ d₂ : ℕ}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {P_E Q_E : Matrix (Fin d₁) (Fin d₁) ℂ} {P_T Q_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hQE : Q_E.IsHermitian) (hQT : Q_T.IsHermitian)
    (Φ : CPTPMap d₁ d₂) (hΦ₁ : Φ.apply ρ₁ = σ₁)
    (hP : ∀ k : Fin Φ.r, P_T * Φ.K k = Φ.K k * P_E)
    (hQ : ∀ k : Fin Φ.r, Q_T * Φ.K k = Φ.K k * Q_E)
    (hzero : P_E * ρ₁ * Q_E = 0) :
    P_T * σ₁ * Q_T = 0 := by
  rw [← hΦ₁, CPTPMap.apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hQstar : (Φ.K k)ᴴ * Q_T = Q_E * (Φ.K k)ᴴ := by
    have h := congrArg conjTranspose (hQ k)
    simpa [conjTranspose_mul, hQE.eq, hQT.eq] using h
  calc P_T * (Φ.K k * ρ₁ * (Φ.K k)ᴴ) * Q_T
      = (P_T * Φ.K k) * ρ₁ * ((Φ.K k)ᴴ * Q_T) := by simp only [Matrix.mul_assoc]
    _ = Φ.K k * (P_E * ρ₁ * Q_E) * (Φ.K k)ᴴ := by
        rw [hP k, hQstar]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- Spectral / diagonal projection intertwining: if `M_E = diag(ev_E)` and `M_T = diag(ev_T)`
    satisfy `M_T * K = K * M_E`, then the indicator diagonal projections for any value `λ`
    automatically satisfy `P_T(λ) * K = K * P_E(λ)`! -/
lemma diag_indicator_intertwine {d₁ d₂ : ℕ}
    {ev_E : Fin d₁ → ℂ} {ev_T : Fin d₂ → ℂ} {K : Matrix (Fin d₂) (Fin d₁) ℂ}
    (hinter : Matrix.diagonal ev_T * K = K * Matrix.diagonal ev_E) (μ : ℂ) :
    Matrix.diagonal (fun i => if ev_T i = μ then (1 : ℂ) else 0) * K =
    K * Matrix.diagonal (fun j => if ev_E j = μ then (1 : ℂ) else 0) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hk : K i j = 0
  · simp [hk]
  · have hij := congrFun (congrFun hinter i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have heq : ev_T i = ev_E j := by
      apply mul_right_cancel₀ hk
      rw [hij, mul_comm]
    rw [heq, mul_comm]

/-! ## 4. Corollary 2: Arbitrary Natural-Order Moment Invariance & Catalytic Cancellation -/

lemma pow_intertwine_of_intertwine {d₁ d₂ : ℕ}
    {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    {K : Matrix (Fin d₂) (Fin d₁) ℂ} (h : M_T * K = K * M_E) :
    ∀ p : ℕ, (M_T ^ p) * K = K * (M_E ^ p)
  | 0 => by simp
  | p + 1 => by
    calc (M_T ^ (p + 1)) * K = (M_T ^ p) * (M_T * K) := by rw [pow_succ, Matrix.mul_assoc]
      _ = ((M_T ^ p) * K) * M_E := by rw [h, Matrix.mul_assoc]
      _ = K * (M_E ^ (p + 1)) := by rw [pow_intertwine_of_intertwine h p, Matrix.mul_assoc, ← pow_succ]

/-- **Corollary 2a (All Natural-Number Order Moments Preserved)**:
    Whenever `M_T * K_k = K_k * M_E` for all `k` and `Φ(ρ₁) = σ₁`,
    `Tr(σ₁ * M_T^p) = Tr(ρ₁ * M_E^p)` holds for every `p ∈ ℕ`! -/
theorem moment_pow_preserved_of_intertwining {d₁ d₂ : ℕ}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (Φ : CPTPMap d₁ d₂) (hΦ₁ : Φ.apply ρ₁ = σ₁)
    (hinter : ∀ k : Fin Φ.r, M_T * Φ.K k = Φ.K k * M_E) (p : ℕ) :
    Matrix.trace (σ₁ * (M_T ^ p)) = Matrix.trace (ρ₁ * (M_E ^ p)) := by
  rw [← hΦ₁, CPTPMap.apply, Finset.sum_mul, trace_sum]
  have hterm : ∀ k : Fin Φ.r,
      Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * (M_T ^ p)) =
      Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * (M_E ^ p)) := by
    intro k
    calc Matrix.trace (Φ.K k * ρ₁ * (Φ.K k)ᴴ * (M_T ^ p))
        = Matrix.trace (Φ.K k * (ρ₁ * (Φ.K k)ᴴ * (M_T ^ p))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((ρ₁ * (Φ.K k)ᴴ * (M_T ^ p)) * Φ.K k) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ρ₁ * (Φ.K k)ᴴ * ((M_T ^ p) * Φ.K k)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * (M_E ^ p)) := by
          rw [pow_intertwine_of_intertwine (hinter k) p]
          simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    Φ.trace_preserving, Matrix.mul_one]

/-- Strict positivity and zero imaginary part of `Tr(ρ * M^p)` when `ρ, M ≻ 0` and `0 < d`. -/
lemma moment_re_pos_and_im_zero {d : ℕ} (hd : 0 < d)
    {ρ M : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPD ρ) (hM : IsPD M) (p : ℕ) :
    0 < (Matrix.trace (ρ * (M ^ p))).re ∧ (Matrix.trace (ρ * (M ^ p))).im = 0 := by
  let S := matPow hρ.1 (1 / 2)
  have hSH : S.IsHermitian := isHermitian_matPow hρ.1 _
  have hMp : IsPD (M ^ p) := by
    rw [← matPow_nat hM p]
    exact isPD_matPow hM (p : ℝ)
  have hconj_pd : IsPD (S * (M ^ p) * S) :=
    isPD_conj_hermitian_inv hSH (matPow_neg_mul_self hρ (1 / 2)) hMp
  have htr_eq : Matrix.trace (ρ * (M ^ p)) = Matrix.trace (S * (M ^ p) * S) := by
    have hρ2 : ρ = S * S := (matPow_half_sq hρ).symm
    calc Matrix.trace (ρ * (M ^ p))
        = Matrix.trace (S * (S * (M ^ p))) := by rw [hρ2, Matrix.mul_assoc]
      _ = Matrix.trace ((S * (M ^ p)) * S) := Matrix.trace_mul_comm _ _
  rw [htr_eq]
  exact ⟨hconj_pd.trace_re_pos hd, isHermitian_trace_im_zero hconj_pd.1⟩

/-- **Corollary 2b (Universal Faithful Quantum Catalyst Moment Cancellation Theorem)**:
    Let `X, Y` be 2-hypothesis experiments (`d₁, d₂ > 0`) with `X₁, Y₁, M_X, M_Y ≻ 0` satisfying
    `M_X X₁ M_X = X₀`, `M_Y Y₁ M_Y = Y₀`, and equal root fidelity `Re Tr(X₁ M_X) = Re Tr(Y₁ M_Y)`.
    If for SOME block length `n ≥ 1` and SOME finite-dimensional faithful quantum catalyst
    `K : Experiment 2 d_k` (`0 < d_k`, `IsFaithfulExperiment K`), we have
    `(X^{⊗ n} ⊗ₑ K) → (Y^{⊗ n} ⊗ₑ K)`, then for EVERY natural order `p ∈ ℕ`:
    `Re Tr(X₁ * M_X^p) = Re Tr(Y₁ * M_Y^p)`! -/
theorem faithful_catalytic_moment_cancel {d₁ d₂ d_k : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdk : 0 < d_k)
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_k}
    {M_X : Matrix (Fin d₁) (Fin d₁) ℂ} {M_Y : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hX₁ : IsPD (X 1)) (hY₁ : IsPD (Y 1))
    (hMX : IsPD M_X) (hMY : IsPD M_Y)
    (hEqX : M_X * X 1 * M_X = X 0) (hEqY : M_Y * Y 1 * M_Y = Y 0)
    (hFidXY : (Matrix.trace (X 1 * M_X)).re = (Matrix.trace (Y 1 * M_Y)).re)
    (hK : IsFaithfulExperiment K)
    {n : ℕ} (hn : 1 ≤ n)
    (hconv : CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K)
    (p : ℕ) :
    (Matrix.trace (X 1 * (M_X ^ p))).re = (Matrix.trace (Y 1 * (M_Y ^ p))).re := by
  -- Construct positive-definite Riccati operator `M_K ≻ 0` for the arbitrary faithful catalyst `K`!
  let M_K := riccatiOp (K 0) (K 1) (hK 0).1 (hK 1).1
  have hMK : IsPD M_K := isPD_riccatiOp (K 0) (K 1) (hK 0).1 (hK 1).1
  have hEqK : M_K * K 1 * M_K = K 0 := riccatiOp_mul_eq (K 0) (K 1) (hK 0).1 (hK 1).1
  -- Construct composite Riccati operators `M_E = M_X^{⊗ n} ⊗ M_K` and `M_T = M_Y^{⊗ n} ⊗ M_K`
  let M_E := matTensorPow M_X n ⊗ₘ M_K
  let M_T := matTensorPow M_Y n ⊗ₘ M_K
  have hME : IsPD M_E := isPD_matTensor (isPD_matTensorPow hMX n) hMK
  have hMT : IsPD M_T := isPD_matTensor (isPD_matTensorPow hMY n) hMK
  have hρ₁ : IsPD ((expTensorPow X n ⊗ₑ K) 1) :=
    isPD_matTensor (isPD_matTensorPow hX₁ n) (hK 1).1
  have hEqXn : ∀ m : ℕ, matTensorPow M_X m * matTensorPow (X 1) m * matTensorPow M_X m =
      matTensorPow (X 0) m := by
    intro m
    rw [matTensorPow_mul, matTensorPow_mul, hEqX]
  have hEqYn : ∀ m : ℕ, matTensorPow M_Y m * matTensorPow (Y 1) m * matTensorPow M_Y m =
      matTensorPow (Y 0) m := by
    intro m
    rw [matTensorPow_mul, matTensorPow_mul, hEqY]
  have hEqE : M_E * (expTensorPow X n ⊗ₑ K) 1 * M_E = (expTensorPow X n ⊗ₑ K) 0 := by
    simp only [M_E, expTensor, expTensorPow]
    rw [matTensor_mul, matTensor_mul, hEqXn n, hEqK]
  have hEqT : M_T * (expTensorPow Y n ⊗ₑ K) 1 * M_T = (expTensorPow Y n ⊗ₑ K) 0 := by
    simp only [M_T, expTensor, expTensorPow]
    rw [matTensor_mul, matTensor_mul, hEqYn n, hEqK]
  -- Helper to factor traces `(Tr(A * M^q))^n * Tr(K₁ * M_K^q)` as pure real numbers
  have hreal_trace : ∀ (q : ℕ),
      Matrix.trace (X 1 * (M_X ^ q)) = (((Matrix.trace (X 1 * (M_X ^ q))).re : ℝ) : ℂ) ∧
      Matrix.trace (Y 1 * (M_Y ^ q)) = (((Matrix.trace (Y 1 * (M_Y ^ q))).re : ℝ) : ℂ) ∧
      Matrix.trace (K 1 * (M_K ^ q)) = (((Matrix.trace (K 1 * (M_K ^ q))).re : ℝ) : ℂ) := by
    intro q
    refine ⟨?_, ?_, ?_⟩
    · exact Complex.ext rfl (moment_re_pos_and_im_zero hd₁ hX₁ hMX q).2
    · exact Complex.ext rfl (moment_re_pos_and_im_zero hd₂ hY₁ hMY q).2
    · exact Complex.ext rfl (moment_re_pos_and_im_zero hdk (hK 1).1 hMK q).2
  -- Check root-fidelity equality (`q = 1`) on `X^{⊗ n} ⊗ K` and `Y^{⊗ n} ⊗ K`
  have hFidComp : (Matrix.trace (((expTensorPow Y n ⊗ₑ K) 1) * M_T)).re =
      (Matrix.trace (((expTensorPow X n ⊗ₑ K) 1) * M_E)).re := by
    have hL : Matrix.trace (((expTensorPow Y n ⊗ₑ K) 1) * M_T) =
        (Matrix.trace (Y 1 * M_Y)) ^ n * Matrix.trace (K 1 * M_K) := by
      simp only [M_T, expTensor, expTensorPow]
      rw [matTensor_mul, matTensor_trace, matTensorPow_mul, matTensorPow_trace]
    have hR : Matrix.trace (((expTensorPow X n ⊗ₑ K) 1) * M_E) =
        (Matrix.trace (X 1 * M_X)) ^ n * Matrix.trace (K 1 * M_K) := by
      simp only [M_E, expTensor, expTensorPow]
      rw [matTensor_mul, matTensor_trace, matTensorPow_mul, matTensorPow_trace]
    have ⟨hX1c, hY1c, _⟩ := hreal_trace 1
    simp only [pow_one] at hX1c hY1c
    have hXYc : Matrix.trace (X 1 * M_X) = Matrix.trace (Y 1 * M_Y) := by
      rw [hX1c, hY1c, hFidXY]
    rw [hL, hR, hXYc]
  -- Extract the CPTP channel `Φ` and invoke Master Kraus Intertwining + Moment Invariance!
  rcases hconv with ⟨Φ, hΦ⟩
  have hinter := kraus_intertwining_of_rootFidelity_eq hρ₁ hME.1 hMT hEqE hEqT
    Φ (hΦ 0) (hΦ 1) hFidComp
  have hmom := moment_pow_preserved_of_intertwining Φ (hΦ 1) hinter p
  -- Factor `hmom` on both sides: `(Tr(Y₁ M_Y^p))^n * Tr(K₁ M_K^p) = (Tr(X₁ M_X^p))^n * Tr(K₁ M_K^p)`
  have hmomY : Matrix.trace (((expTensorPow Y n ⊗ₑ K) 1) * (M_T ^ p)) =
      (Matrix.trace (Y 1 * (M_Y ^ p))) ^ n * Matrix.trace (K 1 * (M_K ^ p)) := by
    simp only [M_T, expTensor, expTensorPow]
    rw [matTensor_pow, matTensor_mul, matTensor_trace, matTensorPow_pow,
      matTensorPow_mul, matTensorPow_trace]
  have hmomX : Matrix.trace (((expTensorPow X n ⊗ₑ K) 1) * (M_E ^ p)) =
      (Matrix.trace (X 1 * (M_X ^ p))) ^ n * Matrix.trace (K 1 * (M_K ^ p)) := by
    simp only [M_E, expTensor, expTensorPow]
    rw [matTensor_pow, matTensor_mul, matTensor_trace, matTensorPow_pow,
      matTensorPow_mul, matTensorPow_trace]
  rw [hmomY, hmomX] at hmom
  have ⟨hXpc, hYpc, hKpc⟩ := hreal_trace p
  rw [hXpc, hYpc, hKpc] at hmom
  norm_cast at hmom
  have hKpos : 0 < (Matrix.trace (K 1 * (M_K ^ p))).re :=
    (moment_re_pos_and_im_zero hdk (hK 1).1 hMK p).1
  have hpow_eq : ((Matrix.trace (Y 1 * (M_Y ^ p))).re) ^ n =
      ((Matrix.trace (X 1 * (M_X ^ p))).re) ^ n :=
    mul_right_cancel₀ (ne_of_gt hKpos) hmom
  have hXpos : 0 ≤ (Matrix.trace (X 1 * (M_X ^ p))).re :=
    le_of_lt (moment_re_pos_and_im_zero hd₁ hX₁ hMX p).1
  have hYpos : 0 ≤ (Matrix.trace (Y 1 * (M_Y ^ p))).re :=
    le_of_lt (moment_re_pos_and_im_zero hd₂ hY₁ hMY p).1
  have hn0 : n ≠ 0 := by omega
  exact ((pow_left_inj₀ hYpos hXpos hn0).mp hpow_eq).symm

end QuantumCritical
