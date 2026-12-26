module

public import QuantumCat.IntertwiningChoi

/-!
# Strict Advantage of Non-Commuting Qubit Catalysis & Multi-Copy Self-Healing
(`QuantumCat/PureQuantumCatalysis.lean` — `qubit activation`)

This module formalizes Pillar I (`qubit activation`): an explicit 4-dimensional rational, faithful,
bilateral-irreducible binary quantum experiment pair `(binaryCatX4, binaryCatY4)` at frequency base `p = 3`
exhibiting a strict gap between quantum (non-commuting) catalysis and all finite-dimensional
classical (commuting) catalysts, together with multi-copy unassisted self-healing:

1. **Rational Faithful Irreducible Construction**:
   `binaryCatX4, binaryCatY4 : Experiment 2 4` have purely rational entries (`c² = 729 / 205`, diagonal `1/4`
   on row `1`, `B_X` off-diagonal `2⁻⁶` on edges `{01, 12, 23, 03}`, `B_Y` off-diagonal `2⁻³⁴` on
   edges `{02, 12, 23}`), satisfy `IsFaithfulExperiment`, `IsIrreducibleExperiment`, and have
   identical root fidelity.
2. **Universal Finite-Dimensional Classical (Commuting) Catalyst Failure**:
   For **every** dimension `d_c : ℕ` and **every** pairwise non-orthogonal (or faithful) commuting
   catalyst `K : Experiment 2 d_c` (`K 0 * K 1 = K 1 * K 0`), there exists NO physical `CPTPMap`
   converting `binaryCatX4 ⊗ₑ K` to `binaryCatY4 ⊗ₑ K` (`¬ CatalyticConvertibleWith binaryCatX4 binaryCatY4 K`).
   In particular, `¬ ExactConvertible binaryCatX4 binaryCatY4` and no 1D catalyst can activate `binaryCatX4 → binaryCatY4`.
3. **Single Non-Commuting Qubit Catalyst Activation & 1-Copy Preparation**:
   The explicit 2-dimensional rational faithful non-commuting qubit catalyst `binaryCatKubit : Experiment 2 2`
   (`c_K² = 9 / 5`, `B_K` off-diagonal `2⁻¹⁶`, `binaryCatKubit 0 * binaryCatKubit 1 ≠ binaryCatKubit 1 * binaryCatKubit 0`)
   achieves exact catalytic conversion `CatalyticConvertibleWith binaryCatX4 binaryCatY4 binaryCatKubit`, and a single
   copy of `binaryCatX4` prepares `binaryCatKubit` via an explicit 12-Kraus measure-and-prepare `CPTPMap 4 2`
   (`ExactConvertible binaryCatX4 binaryCatKubit`).
4. **Multi-Copy Unassisted Self-Healing (`n ≥ 2`) & First-Block Catalytic Dimension Jump**:
   Without any catalyst, `ExactConvertible (expTensorPow binaryCatX4 n) (expTensorPow binaryCatY4 n)` holds for
   `n = 2`, `n = 3`, and hence **every** `n ≥ 2`, demonstrating that the minimum catalytic dimension
   jumps from `2` at `n = 1` down to `1` (unassisted) for all `n ≥ 2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCat

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Real Kronecker Tensor Helpers for `intertwining_choi_cptp_of_pointwise_supply` -/

/-- Real square matrix Kronecker tensor product matching `matTensor` under `Complex.ofReal`. -/
def matTensorReal {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℝ)
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℝ :=
  Matrix.of fun p q =>
    A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
    B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

@[simp]
lemma matTensorReal_apply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℝ)
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (p q : Fin (d₁ * d₂)) :
    matTensorReal A B p q =
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl

lemma matTensorReal_map_ofReal {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℝ)
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (matTensorReal A B).map Complex.ofReal =
      A.map Complex.ofReal ⊗ₘ B.map Complex.ofReal := by
  ext p q
  simp [matTensor_apply, matTensorReal_apply]

lemma matTensorReal_symm {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℝ}
    {B : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ k l, B k l = B l k) :
    ∀ p q : Fin (d₁ * d₂), matTensorReal A B p q = matTensorReal A B q p := by
  intro p q
  simp only [matTensorReal_apply]
  rw [hA, hB]

lemma diagonal_matTensor_diagonal_real {d₁ d₂ : ℕ} (m₁ : Fin d₁ → ℝ) (m₂ : Fin d₂ → ℝ) :
    diagonal (fun p : Fin (d₁ * d₂) =>
        ((m₁ (finProdFinEquiv.symm p).1 * m₂ (finProdFinEquiv.symm p).2 : ℝ) : ℂ)) =
      diagonal (fun i => (m₁ i : ℂ)) ⊗ₘ diagonal (fun k => (m₂ k : ℂ)) := by
  ext p q
  rw [matTensor_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [diagonal_apply_ne _ hpq]
    have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
      fun h => hpq (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [diagonal_apply_ne _ h2, mul_zero]
    · rw [diagonal_apply_ne _ h1, zero_mul]

/-! ## 2. Explicit 4D Rational Quantum Pair `(binaryCatX4, binaryCatY4)` and Qubit Catalyst `binaryCatKubit` -/

/-- Adjacency predicate for `B_X` off-diagonal edges `{01, 12, 23, 03}` (and transposes). -/
def isBinaryCatalysisXOffEdge (i j : Fin 4) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 0 && j == 3) || (i == 3 && j == 0)

/-- Adjacency predicate for `B_Y` off-diagonal edges `{02, 12, 23}` (and transposes). -/
def isBinaryCatalysisYOffEdge (i j : Fin 4) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2)

/-- Real matrix `B_X` for `binaryCatX4`: diagonal `1/4`, edges `01, 12, 23, 03` equal `2⁻⁶`. -/
def binaryCatBXReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = j then (1 : ℝ) / 4
    else if isBinaryCatalysisXOffEdge i j then (2 : ℝ)⁻¹ ^ 6
    else 0

/-- Real matrix `B_Y` for `binaryCatY4`: diagonal `1/4`, edges `02, 12, 23` equal `2⁻³⁴`. -/
def binaryCatBYReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = j then (1 : ℝ) / 4
    else if isBinaryCatalysisYOffEdge i j then (2 : ℝ)⁻¹ ^ 34
    else 0

/-- Real matrix `A_X = M_4 B_X M_4` at `p = 3` (`c² = 729 / 205`, purely rational entries!). -/
def binaryCatAXReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ((729 : ℝ) / 205 / (3 : ℝ) ^ ((i : ℕ) + (j : ℕ))) * binaryCatBXReal i j

/-- Real matrix `A_Y = M_4 B_Y M_4` at `p = 3` (`c² = 729 / 205`, purely rational entries!). -/
def binaryCatAYReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ((729 : ℝ) / 205 / (3 : ℝ) ^ ((i : ℕ) + (j : ℕ))) * binaryCatBYReal i j

/-- Explicit 4D source experiment `X^{(4)}` of `qubit activation` at `p = 3`. -/
def binaryCatX4 : Experiment 2 4 :=
  ![binaryCatAXReal.map Complex.ofReal, binaryCatBXReal.map Complex.ofReal]

/-- Explicit 4D target experiment `Y^{(4)}` of `qubit activation` at `p = 3`. -/
def binaryCatY4 : Experiment 2 4 :=
  ![binaryCatAYReal.map Complex.ofReal, binaryCatBYReal.map Complex.ofReal]

/-- Spectral scaling profile `m_x = √(729/205) · 3⁻ˣ` of `M_4` at `p = 3`. -/
def binaryCatM4Vec (x : Fin 4) : ℝ :=
  Real.sqrt ((729 : ℝ) / 205) / (3 : ℝ) ^ (x : ℕ)

/-- Diagonal geometric-mean operator `M_4 = diag(binaryCatM4Vec)` for `binaryCatX4` and `binaryCatY4`. -/
def binaryCatM4 : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal (fun x => (binaryCatM4Vec x : ℂ))

/-- Inverse diagonal operator `M_4⁻¹`. -/
def binaryCatM4Inv : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal (fun x => (((binaryCatM4Vec x)⁻¹ : ℝ) : ℂ))

/-- Real matrix `B_K` for the 2D non-commuting qubit catalyst `binaryCatKubit`:
    diagonal `1/2`, off-diagonal `2⁻¹⁶`. -/
def binaryCatBKReal : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k l =>
    if k = l then (1 : ℝ) / 2 else (2 : ℝ)⁻¹ ^ 16

/-- Real matrix `A_K = M_K B_K M_K` at `p = 3` (`c_K² = 9 / 5`, purely rational entries!). -/
def binaryCatAKReal : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k l =>
    ((9 : ℝ) / 5 / (3 : ℝ) ^ ((k : ℕ) + (l : ℕ))) * binaryCatBKReal k l

/-- Explicit 2D non-commuting qubit catalyst `K_qubit` of `qubit activation` at `p = 3`. -/
def binaryCatKubit : Experiment 2 2 :=
  ![binaryCatAKReal.map Complex.ofReal, binaryCatBKReal.map Complex.ofReal]

/-- Spectral scaling profile `m_K(k) = √(9/5) · 3⁻ᵏ` of `M_K` at `p = 3`. -/
def binaryCatMKVec (k : Fin 2) : ℝ :=
  Real.sqrt ((9 : ℝ) / 5) / (3 : ℝ) ^ (k : ℕ)

/-- Diagonal geometric-mean operator `M_K = diag(binaryCatMKVec)` for `binaryCatKubit`. -/
def binaryCatMK : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun k => (binaryCatMKVec k : ℂ))

/-! ### Basic Structural Properties: Rationality, Faithfulness, Irreducibility, Non-Commutativity -/

lemma binaryCatM4Vec_pos (x : Fin 4) : 0 < binaryCatM4Vec x := by
  unfold binaryCatM4Vec
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)

lemma binaryCatM4Vec_injective : Function.Injective binaryCatM4Vec := by
  intro x y hxy
  unfold binaryCatM4Vec at hxy
  have hc : (0 : ℝ) < Real.sqrt ((729 : ℝ) / 205) := Real.sqrt_pos.mpr (by norm_num)
  have hx_pos : (0 : ℝ) < (3 : ℝ) ^ (x : ℕ) := by positivity
  have hy_pos : (0 : ℝ) < (3 : ℝ) ^ (y : ℕ) := by positivity
  have hpow : (3 : ℝ) ^ (x : ℕ) = (3 : ℝ) ^ (y : ℕ) := by
    have h1 : Real.sqrt ((729 : ℝ) / 205) * (3 : ℝ) ^ (y : ℕ) =
        Real.sqrt ((729 : ℝ) / 205) * (3 : ℝ) ^ (x : ℕ) :=
      (div_eq_div_iff (ne_of_gt hx_pos) (ne_of_gt hy_pos)).mp hxy
    exact (mul_left_cancel₀ (ne_of_gt hc) h1).symm
  fin_cases x <;> fin_cases y <;> first | rfl | (norm_num at hpow)

lemma binaryCatM4Vec_mul (x y : Fin 4) :
    binaryCatM4Vec x * binaryCatM4Vec y = (729 : ℝ) / 205 / (3 : ℝ) ^ ((x : ℕ) + (y : ℕ)) := by
  unfold binaryCatM4Vec
  have hsq : Real.sqrt ((729 : ℝ) / 205) * Real.sqrt ((729 : ℝ) / 205) = (729 : ℝ) / 205 :=
    Real.mul_self_sqrt (by norm_num)
  rw [div_mul_div_comm, hsq, pow_add]

lemma binaryCatMKVec_pos (k : Fin 2) : 0 < binaryCatMKVec k := by
  unfold binaryCatMKVec
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)

lemma binaryCatMKVec_mul (k l : Fin 2) :
    binaryCatMKVec k * binaryCatMKVec l = (9 : ℝ) / 5 / (3 : ℝ) ^ ((k : ℕ) + (l : ℕ)) := by
  unfold binaryCatMKVec
  have hsq : Real.sqrt ((9 : ℝ) / 5) * Real.sqrt ((9 : ℝ) / 5) = (9 : ℝ) / 5 :=
    Real.mul_self_sqrt (by norm_num)
  rw [div_mul_div_comm, hsq, pow_add]

lemma binaryCatBXReal_symm (i j : Fin 4) : binaryCatBXReal i j = binaryCatBXReal j i := by
  fin_cases i <;> fin_cases j <;> norm_num [binaryCatBXReal, isBinaryCatalysisXOffEdge]

lemma binaryCatBYReal_symm (i j : Fin 4) : binaryCatBYReal i j = binaryCatBYReal j i := by
  fin_cases i <;> fin_cases j <;> norm_num [binaryCatBYReal, isBinaryCatalysisYOffEdge]

lemma binaryCatBKReal_symm (k l : Fin 2) : binaryCatBKReal k l = binaryCatBKReal l k := by
  fin_cases k <;> fin_cases l <;> norm_num [binaryCatBKReal]

lemma binaryCatX4_row0_eq_M4_conj : binaryCatX4 0 = binaryCatM4 * binaryCatX4 1 * binaryCatM4 := by
  unfold binaryCatX4 binaryCatM4
  ext i j
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_diagonal, diagonal_mul,
    Matrix.map_apply, binaryCatAXReal, Matrix.of_apply]
  rw [← binaryCatM4Vec_mul i j]
  push_cast
  ring

lemma binaryCatY4_row0_eq_M4_conj : binaryCatY4 0 = binaryCatM4 * binaryCatY4 1 * binaryCatM4 := by
  unfold binaryCatY4 binaryCatM4
  ext i j
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_diagonal, diagonal_mul,
    Matrix.map_apply, binaryCatAYReal, Matrix.of_apply]
  rw [← binaryCatM4Vec_mul i j]
  push_cast
  ring

lemma binaryCatKubit_row0_eq_MK_conj : binaryCatKubit 0 = binaryCatMK * binaryCatKubit 1 * binaryCatMK := by
  unfold binaryCatKubit binaryCatMK
  ext k l
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_diagonal, diagonal_mul,
    Matrix.map_apply, binaryCatAKReal, Matrix.of_apply]
  rw [← binaryCatMKVec_mul k l]
  push_cast
  ring

lemma binaryCatM4_mul_inv : binaryCatM4 * binaryCatM4Inv = 1 ∧ binaryCatM4Inv * binaryCatM4 = 1 := by
  constructor <;> (
    unfold binaryCatM4 binaryCatM4Inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hne : (binaryCatM4Vec i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (binaryCatM4Vec_pos i))
      push_cast
      simp [mul_inv_cancel₀ hne, inv_mul_cancel₀ hne]
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h])

/-- Every matrix entry of `binaryCatX4` and `binaryCatY4` is an exact rational number! -/
theorem binaryCatX4_binaryCatY4_entries_rational (l : Fin 2) (i j : Fin 4) :
    (∃ q : ℚ, binaryCatX4 l i j = (q : ℂ)) ∧ (∃ q : ℚ, binaryCatY4 l i j = (q : ℂ)) := by
  constructor
  · fin_cases l
    · refine ⟨((729 : ℚ) / 205 / (3 : ℚ) ^ ((i : ℕ) + (j : ℕ))) *
        (if i = j then (1 : ℚ) / 4 else if isBinaryCatalysisXOffEdge i j then (2 : ℚ)⁻¹ ^ 6 else 0), ?_⟩
      change ((binaryCatAXReal i j : ℝ) : ℂ) = _
      unfold binaryCatAXReal binaryCatBXReal
      fin_cases i <;> fin_cases j <;> norm_num [isBinaryCatalysisXOffEdge]
    · refine ⟨if i = j then (1 : ℚ) / 4 else if isBinaryCatalysisXOffEdge i j then (2 : ℚ)⁻¹ ^ 6 else 0, ?_⟩
      change ((binaryCatBXReal i j : ℝ) : ℂ) = _
      unfold binaryCatBXReal
      fin_cases i <;> fin_cases j <;> norm_num [isBinaryCatalysisXOffEdge]
  · fin_cases l
    · refine ⟨((729 : ℚ) / 205 / (3 : ℚ) ^ ((i : ℕ) + (j : ℕ))) *
        (if i = j then (1 : ℚ) / 4 else if isBinaryCatalysisYOffEdge i j then (2 : ℚ)⁻¹ ^ 34 else 0), ?_⟩
      change ((binaryCatAYReal i j : ℝ) : ℂ) = _
      unfold binaryCatAYReal binaryCatBYReal
      fin_cases i <;> fin_cases j <;> norm_num [isBinaryCatalysisYOffEdge]
    · refine ⟨if i = j then (1 : ℚ) / 4 else if isBinaryCatalysisYOffEdge i j then (2 : ℚ)⁻¹ ^ 34 else 0, ?_⟩
      change ((binaryCatBYReal i j : ℝ) : ℂ) = _
      unfold binaryCatBYReal
      fin_cases i <;> fin_cases j <;> norm_num [isBinaryCatalysisYOffEdge]

/-- `binaryCatX4` is a faithful (strictly positive definite, trace-one) 4D experiment. -/
theorem isFaithful_binaryCatX4 : IsFaithfulExperiment binaryCatX4 := by
  have hB_pd : IsPD (binaryCatX4 1) := by
    change IsPD (binaryCatBXReal.map Complex.ofReal)
    refine isPD_of_strict_diag_dominant_real binaryCatBXReal_symm fun i => ?_
    fin_cases i <;>
      simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four, binaryCatBXReal, isBinaryCatalysisXOffEdge] <;>
      norm_num
  intro l
  fin_cases l
  · change IsFaithfulState (binaryCatX4 0)
    refine ⟨?_, ?_⟩
    · rw [binaryCatX4_row0_eq_M4_conj]
      exact isPD_conj_pos_diag hB_pd binaryCatM4Vec_pos
    · change Matrix.trace (binaryCatAXReal.map Complex.ofReal) = 1
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, binaryCatAXReal, binaryCatBXReal]
      norm_num
  · change IsFaithfulState (binaryCatX4 1)
    refine ⟨hB_pd, ?_⟩
    change Matrix.trace (binaryCatBXReal.map Complex.ofReal) = 1
    simp [Matrix.trace, Matrix.diag, binaryCatBXReal]

/-- `binaryCatY4` is a faithful (strictly positive definite, trace-one) 4D experiment. -/
theorem isFaithful_binaryCatY4 : IsFaithfulExperiment binaryCatY4 := by
  have hB_pd : IsPD (binaryCatY4 1) := by
    change IsPD (binaryCatBYReal.map Complex.ofReal)
    refine isPD_of_strict_diag_dominant_real binaryCatBYReal_symm fun i => ?_
    fin_cases i <;>
      simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four, binaryCatBYReal, isBinaryCatalysisYOffEdge] <;>
      norm_num
  intro l
  fin_cases l
  · change IsFaithfulState (binaryCatY4 0)
    refine ⟨?_, ?_⟩
    · rw [binaryCatY4_row0_eq_M4_conj]
      exact isPD_conj_pos_diag hB_pd binaryCatM4Vec_pos
    · change Matrix.trace (binaryCatAYReal.map Complex.ofReal) = 1
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, binaryCatAYReal, binaryCatBYReal]
      norm_num
  · change IsFaithfulState (binaryCatY4 1)
    refine ⟨hB_pd, ?_⟩
    change Matrix.trace (binaryCatBYReal.map Complex.ofReal) = 1
    simp [Matrix.trace, Matrix.diag, binaryCatBYReal]

/-- `binaryCatKubit` is a faithful (strictly positive definite, trace-one) 2D qubit catalyst. -/
theorem isFaithful_binaryCatKubit : IsFaithfulExperiment binaryCatKubit := by
  have hB_pd : IsPD (binaryCatKubit 1) := by
    change IsPD (binaryCatBKReal.map Complex.ofReal)
    refine isPD_of_strict_diag_dominant_real binaryCatBKReal_symm fun k => ?_
    fin_cases k <;>
      simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two, binaryCatBKReal] <;>
      norm_num
  intro l
  fin_cases l
  · change IsFaithfulState (binaryCatKubit 0)
    refine ⟨?_, ?_⟩
    · rw [binaryCatKubit_row0_eq_MK_conj]
      exact isPD_conj_pos_diag hB_pd binaryCatMKVec_pos
    · change Matrix.trace (binaryCatAKReal.map Complex.ofReal) = 1
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, binaryCatAKReal, binaryCatBKReal]
      norm_num
  · change IsFaithfulState (binaryCatKubit 1)
    refine ⟨hB_pd, ?_⟩
    change Matrix.trace (binaryCatBKReal.map Complex.ofReal) = 1
    simp [Matrix.trace, Matrix.diag, binaryCatBKReal]

/-- `binaryCatKubit` is genuinely non-commuting (`binaryCatKubit 0 * binaryCatKubit 1 ≠ binaryCatKubit 1 * binaryCatKubit 0`). -/
theorem binaryCatKubit_noncommuting : binaryCatKubit 0 * binaryCatKubit 1 ≠ binaryCatKubit 1 * binaryCatKubit 0 := by
  intro hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  simp only [binaryCatKubit, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, binaryCatAKReal, binaryCatBKReal,
    Matrix.of_apply] at h01
  have hre := congrArg Complex.re h01
  norm_num at hre

/-- `binaryCatX4` is irreducible (its joint commutant consists solely of scalar multiples of `1`). -/
theorem isIrreducible_binaryCatX4 : IsIrreducibleExperiment binaryCatX4 := by
  have heq : binaryCatX4 = ![binaryCatM4 * binaryCatX4 1 * binaryCatM4, binaryCatX4 1] := by
    ext l i j
    fin_cases l
    · change (binaryCatX4 0) i j = (binaryCatM4 * binaryCatX4 1 * binaryCatM4) i j
      rw [binaryCatX4_row0_eq_M4_conj]
    · rfl
  rw [heq]
  refine isIrreducible_of_simple_diag_and_connected binaryCatM4Vec_pos binaryCatM4Vec_injective
    (isFaithful_binaryCatX4 1).1 0 fun i => ?_
  have h01 : binaryCatX4 1 0 1 ≠ 0 := by
    change ((binaryCatBXReal 0 1 : ℝ) : ℂ) ≠ 0; norm_num [binaryCatBXReal, isBinaryCatalysisXOffEdge]
  have h12 : binaryCatX4 1 1 2 ≠ 0 := by
    change ((binaryCatBXReal 1 2 : ℝ) : ℂ) ≠ 0; norm_num [binaryCatBXReal, isBinaryCatalysisXOffEdge]
  have h03 : binaryCatX4 1 0 3 ≠ 0 := by
    change ((binaryCatBXReal 0 3 : ℝ) : ℂ) ≠ 0; norm_num [binaryCatBXReal, isBinaryCatalysisXOffEdge]
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl h01
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl h01) h12
  · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl h03

/-- `binaryCatY4` is irreducible (its joint commutant consists solely of scalar multiples of `1`). -/
theorem isIrreducible_binaryCatY4 : IsIrreducibleExperiment binaryCatY4 := by
  have heq : binaryCatY4 = ![binaryCatM4 * binaryCatY4 1 * binaryCatM4, binaryCatY4 1] := by
    ext l i j
    fin_cases l
    · change (binaryCatY4 0) i j = (binaryCatM4 * binaryCatY4 1 * binaryCatM4) i j
      rw [binaryCatY4_row0_eq_M4_conj]
    · rfl
  rw [heq]
  refine isIrreducible_of_simple_diag_and_connected binaryCatM4Vec_pos binaryCatM4Vec_injective
    (isFaithful_binaryCatY4 1).1 0 fun i => ?_
  have h02 : binaryCatY4 1 0 2 ≠ 0 := by
    change ((binaryCatBYReal 0 2 : ℝ) : ℂ) ≠ 0; norm_num [binaryCatBYReal, isBinaryCatalysisYOffEdge]
  have h21 : binaryCatY4 1 2 1 ≠ 0 := by
    change ((binaryCatBYReal 2 1 : ℝ) : ℂ) ≠ 0; norm_num [binaryCatBYReal, isBinaryCatalysisYOffEdge]
  have h23 : binaryCatY4 1 2 3 ≠ 0 := by
    change ((binaryCatBYReal 2 3 : ℝ) : ℂ) ≠ 0; norm_num [binaryCatBYReal, isBinaryCatalysisYOffEdge]
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl h02) h21
  · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl h02
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl h02) h23

lemma binaryCat_root_fidelity_eq :
    Matrix.trace (binaryCatY4 1 * binaryCatM4) = Matrix.trace (binaryCatX4 1 * binaryCatM4) := by
  unfold binaryCatM4
  simp only [Matrix.trace, Matrix.diag, mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [binaryCatY4, binaryCatX4, binaryCatBYReal, binaryCatBXReal]

/-! ## 3. Universal Finite-Dimensional Classical (Commuting) Catalyst Failure Theorem -/

/-- Pure cyclic-trace spectral obstruction: no faithful commuting catalyst of any finite dimension
    `d_c` can activate `binaryCatX4 → binaryCatY4`. -/
theorem no_faithful_commuting_catalyst_binaryCatX4_binaryCatY4 {d_c : ℕ}
    (K : Experiment 2 d_c) (hK : IsFaithfulExperiment K)
    (hcomm : K 0 * K 1 = K 1 * K 0) :
    ¬ CatalyticConvertibleWith binaryCatX4 binaryCatY4 K := by
  rintro ⟨Φ, hΦ⟩
  dsimp only [expTensor] at hΦ
  obtain ⟨MK, MK_inv, hMK_pd, hMKinv_pd, hMK_mul, hMKinv_mul, hK0_eq, hMK_K1_comm_imp⟩ :=
    exists_geomMean_intertwiner (hK 0).1 (hK 1).1
  have hMK_K1 : MK * K 1 = K 1 * MK := hMK_K1_comm_imp hcomm
  let M_tot : Matrix (Fin (4 * d_c)) (Fin (4 * d_c)) ℂ := binaryCatM4 ⊗ₘ MK
  let N_tot : Matrix (Fin (4 * d_c)) (Fin (4 * d_c)) ℂ := binaryCatM4Inv ⊗ₘ MK_inv
  have hM4_H : binaryCatM4.IsHermitian := isHermitian_diagonal_real binaryCatM4Vec
  have hMtot_H : M_tot.IsHermitian := isHermitian_matTensor hM4_H hMK_pd.1
  have hNtot_pd : IsPD N_tot :=
    (isPD_diagonal_real (fun x => inv_pos.mpr (binaryCatM4Vec_pos x))).matTensor hMKinv_pd
  have hMN : M_tot * N_tot = 1 := by
    dsimp [M_tot, N_tot]
    rw [matTensor_mul, binaryCatM4_mul_inv.1, hMK_mul, matTensor_one]
  have hNM : N_tot * M_tot = 1 := by
    dsimp [M_tot, N_tot]
    rw [matTensor_mul, binaryCatM4_mul_inv.2, hMKinv_mul, matTensor_one]
  have hρ0 : M_tot * (binaryCatX4 1 ⊗ₘ K 1) * M_tot = binaryCatX4 0 ⊗ₘ K 0 := by
    dsimp [M_tot]
    rw [matTensor_mul, matTensor_mul, ← binaryCatX4_row0_eq_M4_conj, hK0_eq]
  have hσ0 : M_tot * (binaryCatY4 1 ⊗ₘ K 1) * M_tot = binaryCatY4 0 ⊗ₘ K 0 := by
    dsimp [M_tot]
    rw [matTensor_mul, matTensor_mul, ← binaryCatY4_row0_eq_M4_conj, hK0_eq]
  have hfeq : (Matrix.trace ((binaryCatY4 1 ⊗ₘ K 1) * M_tot)).re =
      (Matrix.trace ((binaryCatX4 1 ⊗ₘ K 1) * M_tot)).re := by
    dsimp [M_tot]
    rw [matTensor_mul, matTensor_mul, matTensor_trace, matTensor_trace, binaryCat_root_fidelity_eq]
  have hInter : ∀ r : Fin Φ.r, M_tot * Φ.K r = Φ.K r * M_tot :=
    kraus_intertwining_of_fidelity_eq Φ
      ((isFaithful_binaryCatX4 1).1.matTensor (hK 1).1)
      hMtot_H hMtot_H hNtot_pd hMN hNM hρ0 hσ0 (hΦ 0) (hΦ 1) hfeq
  have hInter_star : ∀ r : Fin Φ.r, (Φ.K r)ᴴ * M_tot = M_tot * (Φ.K r)ᴴ := by
    intro r
    have h := congrArg conjTranspose (hInter r)
    rw [conjTranspose_mul, conjTranspose_mul, hMtot_H.eq] at h
    exact h
  -- Test probe `E_{2, 0} ⊗ I_{d_c}` on `Φ.apply (binaryCatX4 1 ⊗ₘ K 1) = binaryCatY4 1 ⊗ₘ K 1`:
  let E20 : Matrix (Fin 4) (Fin 4) ℂ := matUnit 2 0
  let P20 : Matrix (Fin (4 * d_c)) (Fin (4 * d_c)) ℂ :=
    E20 ⊗ₘ (1 : Matrix (Fin d_c) (Fin d_c) ℂ)
  -- Target trace is `(B_Y)_{0, 2} * Tr(K 1) = 2⁻³⁴ ≠ 0`:
  have hRHS : Matrix.trace ((binaryCatY4 1 ⊗ₘ K 1) * P20) = ((2 : ℂ)⁻¹ ^ 34) := by
    dsimp [P20, E20]
    rw [matTensor_mul, matTensor_trace, Matrix.mul_one, (hK 1).2, mul_one, trace_mul_matUnit]
    change ((binaryCatBYReal 0 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ ^ 34
    norm_num [binaryCatBYReal, isBinaryCatalysisYOffEdge]
  -- Eigen-scaling of `E_{2, 0}` under `binaryCatM4`: `9 • (binaryCatM4 * E20) = E20 * binaryCatM4`:
  have hE20_scale : (9 : ℂ) • (binaryCatM4 * E20) = E20 * binaryCatM4 := by
    unfold binaryCatM4
    ext a b
    simp only [E20, Matrix.smul_apply, diagonal_mul, mul_diagonal, matUnit_apply, smul_eq_mul]
    by_cases h : a = 2 ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩
      have hm : 9 * binaryCatM4Vec 2 = binaryCatM4Vec 0 := by
        unfold binaryCatM4Vec; norm_num; ring
      simp
      exact_mod_cast hm
    · simp [h]
  have hsmul_left : ∀ (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin d_c) (Fin d_c) ℂ),
      c • (A ⊗ₘ B) = (c • A) ⊗ₘ B := by
    intro c A B; ext p q; simp [matTensor_apply, mul_assoc]
  have hP20_scale : (9 : ℂ) • (M_tot * P20) = P20 * M_tot := by
    change (9 : ℂ) • ((binaryCatM4 ⊗ₘ MK) * (E20 ⊗ₘ 1)) = (E20 ⊗ₘ 1) * (binaryCatM4 ⊗ₘ MK)
    rw [matTensor_mul, matTensor_mul, Matrix.mul_one, Matrix.one_mul, hsmul_left, hE20_scale]
  -- Hence `T := Φ.dualApply P20` satisfies `9 • (M_tot * T) = T * M_tot`:
  let T := Φ.dualApply P20
  have hT_scale : (9 : ℂ) • (M_tot * T) = T * M_tot := by
    dsimp [T, CPTPMap.dualApply]
    rw [Matrix.mul_sum, Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      (9 : ℂ) • (M_tot * ((Φ.K r)ᴴ * P20 * Φ.K r))
          = (9 : ℂ) • ((M_tot * (Φ.K r)ᴴ) * P20 * Φ.K r) := by simp [Matrix.mul_assoc]
      _ = (9 : ℂ) • (((Φ.K r)ᴴ * M_tot) * P20 * Φ.K r) := by rw [← hInter_star r]
      _ = (Φ.K r)ᴴ * ((9 : ℂ) • (M_tot * P20)) * Φ.K r := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
            simp [Matrix.mul_assoc]
      _ = (Φ.K r)ᴴ * (P20 * M_tot) * Φ.K r := by rw [hP20_scale]
      _ = (Φ.K r)ᴴ * P20 * (M_tot * Φ.K r) := by simp [Matrix.mul_assoc]
      _ = (Φ.K r)ᴴ * P20 * (Φ.K r * M_tot) := by rw [hInter r]
      _ = ((Φ.K r)ᴴ * P20 * Φ.K r) * M_tot := by simp [Matrix.mul_assoc]
  -- Every basis block `matUnit x y ⊗ₘ K 1` satisfies
  -- `(binaryCatM4Vec y) • (M_tot * (matUnit x y ⊗ₘ K 1)) = (binaryCatM4Vec x) • ((matUnit x y ⊗ₘ K 1) * M_tot)`:
  have hUnit_scale : ∀ x y : Fin 4,
      (binaryCatM4Vec y : ℂ) • (M_tot * (matUnit x y ⊗ₘ K 1)) =
      (binaryCatM4Vec x : ℂ) • ((matUnit x y ⊗ₘ K 1) * M_tot) := by
    intro x y
    have h4 : (binaryCatM4Vec y : ℂ) • (binaryCatM4 * matUnit x y) =
        (binaryCatM4Vec x : ℂ) • (matUnit x y * binaryCatM4) := by
      unfold binaryCatM4
      ext a b
      simp only [Matrix.smul_apply, diagonal_mul, mul_diagonal, matUnit_apply, smul_eq_mul]
      by_cases h : a = x ∧ b = y
      · rcases h with ⟨rfl, rfl⟩; simp [mul_comm]
      · simp [h]
    change (binaryCatM4Vec y : ℂ) • ((binaryCatM4 ⊗ₘ MK) * (matUnit x y ⊗ₘ K 1)) =
      (binaryCatM4Vec x : ℂ) • ((matUnit x y ⊗ₘ K 1) * (binaryCatM4 ⊗ₘ MK))
    rw [matTensor_mul, matTensor_mul, hsmul_left, hsmul_left, h4, hMK_K1]
  -- Cyclic trace vanishing for every `(x, y)` with `binaryCatBXReal x y ≠ 0`:
  have hTerm_zero : ∀ x y : Fin 4,
      (binaryCatBXReal x y : ℂ) * Matrix.trace ((matUnit x y ⊗ₘ K 1) * T) = 0 := by
    intro x y
    by_cases hbx : binaryCatBXReal x y = 0
    · simp [hbx]
    · have hdiff_ne : (9 : ℂ) * (binaryCatM4Vec y : ℂ) - (binaryCatM4Vec x : ℂ) ≠ 0 := by
        have hreal : 9 * binaryCatM4Vec y ≠ binaryCatM4Vec x := by
          intro heq
          have hc_ne : Real.sqrt ((729 : ℝ) / 205) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          have hpow : 9 * (3 : ℝ) ^ (x : ℕ) = (3 : ℝ) ^ (y : ℕ) := by
            unfold binaryCatM4Vec at heq
            have hx_ne : (3 : ℝ) ^ (x : ℕ) ≠ 0 := by positivity
            have hy_ne : (3 : ℝ) ^ (y : ℕ) ≠ 0 := by positivity
            field_simp [hx_ne, hy_ne, hc_ne] at heq
            exact heq
          fin_cases x <;> fin_cases y <;>
          · first
            | (norm_num at hpow; done)
            | (exfalso; apply hbx; norm_num [binaryCatBXReal, isBinaryCatalysisXOffEdge])
        intro h0
        apply hreal
        have h1 : ((9 * binaryCatM4Vec y - binaryCatM4Vec x : ℝ) : ℂ) = 0 := by push_cast; exact h0
        exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h1)
      let S := (matUnit x y ⊗ₘ K 1) * T
      have hS_scale : ((9 : ℂ) * (binaryCatM4Vec y : ℂ)) • (M_tot * S) =
          (binaryCatM4Vec x : ℂ) • (S * M_tot) := by
        calc
          ((9 : ℂ) * (binaryCatM4Vec y : ℂ)) • (M_tot * S)
              = (9 : ℂ) • (((binaryCatM4Vec y : ℂ) • (M_tot * (matUnit x y ⊗ₘ K 1))) * T) := by
                change ((9 : ℂ) * (binaryCatM4Vec y : ℂ)) • (M_tot * ((matUnit x y ⊗ₘ K 1) * T)) = _
                symm
                rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = (9 : ℂ) • (((binaryCatM4Vec x : ℂ) • ((matUnit x y ⊗ₘ K 1) * M_tot)) * T) := by
                rw [hUnit_scale x y]
          _ = (binaryCatM4Vec x : ℂ) • ((matUnit x y ⊗ₘ K 1) * ((9 : ℂ) • (M_tot * T))) := by
                rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul, smul_smul,
                  mul_comm (9 : ℂ) (binaryCatM4Vec x : ℂ), ← smul_smul]
          _ = (binaryCatM4Vec x : ℂ) • (S * M_tot) := by
                rw [hT_scale]
                change _ = (binaryCatM4Vec x : ℂ) • (((matUnit x y ⊗ₘ K 1) * T) * M_tot)
                rw [Matrix.mul_assoc]
      have htr_eq : ((9 : ℂ) * (binaryCatM4Vec y : ℂ)) * Matrix.trace S =
          (binaryCatM4Vec x : ℂ) * Matrix.trace S := by
        have hmulN := congrArg (fun M => Matrix.trace (M * N_tot)) hS_scale
        simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at hmulN
        have hL : Matrix.trace (M_tot * S * N_tot) = Matrix.trace S := by
          rw [Matrix.trace_mul_comm (M_tot * S) N_tot, ← Matrix.mul_assoc, hNM, Matrix.one_mul]
        have hR : Matrix.trace (S * M_tot * N_tot) = Matrix.trace S := by
          rw [Matrix.mul_assoc, hMN, Matrix.mul_one]
        rwa [hL, hR] at hmulN
      have htr0 : Matrix.trace S = 0 := by
        have hsub : ((9 : ℂ) * (binaryCatM4Vec y : ℂ) - (binaryCatM4Vec x : ℂ)) * Matrix.trace S = 0 := by
          rw [sub_mul, htr_eq, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left hdiff_ne
      change (binaryCatBXReal x y : ℂ) * Matrix.trace S = 0
      rw [htr0, mul_zero]
  -- Expand `binaryCatX4 1 = ∑ x, ∑ y, (binaryCatBXReal x y : ℂ) • matUnit x y`:
  have hBX_expand : binaryCatX4 1 =
      ∑ x : Fin 4, ∑ y : Fin 4, (binaryCatBXReal x y : ℂ) • matUnit x y := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [binaryCatX4]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hLHS_zero : Matrix.trace ((binaryCatX4 1 ⊗ₘ K 1) * T) = 0 := by
    rw [hBX_expand, matTensor_sum_left, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [matTensor_sum_left, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← hsmul_left, Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact hTerm_zero x y
  have hduality : Matrix.trace ((binaryCatY4 1 ⊗ₘ K 1) * P20) =
      Matrix.trace ((binaryCatX4 1 ⊗ₘ K 1) * T) := by
    rw [← hΦ 1]
    exact Φ.trace_apply_mul (binaryCatX4 1 ⊗ₘ K 1) P20
  rw [hRHS, hLHS_zero] at hduality
  have hne : ((2 : ℂ)⁻¹ ^ 34) ≠ 0 := pow_ne_zero 34 (inv_ne_zero (by norm_num))
  exact hne hduality

/-- **Universal Finite-Dimensional Classical (Commuting) Catalyst Failure Theorem (`qubit activation §1`)**:
    For **every** dimension `d_c : ℕ` and **every** pairwise non-orthogonal catalyst
    `K : Experiment 2 d_c` (allowing distinct or singular supports!) whose states commute
    (`K 0 * K 1 = K 1 * K 0`), exact catalytic conversion `(binaryCatX4 ⊗ₑ K) → (binaryCatY4 ⊗ₑ K)` is
    impossible! -/
theorem no_commuting_catalyst_binaryCatX4_binaryCatY4 {d_c : ℕ}
    (K : Experiment 2 d_c) (hK : IsPairwiseNonOrthogonal K)
    (hcomm : K 0 * K 1 = K 1 * K 0) :
    ¬ CatalyticConvertibleWith binaryCatX4 binaryCatY4 K := by
  intro hconv
  obtain ⟨d'_c, L, _, _, hL_faith, hL_conv, hL_comm⟩ :=
    compress_nonorthogonal_catalyst_to_faithful
      isFaithful_binaryCatX4 isFaithful_binaryCatY4.isValid hK hconv
  exact no_faithful_commuting_catalyst_binaryCatX4_binaryCatY4 L hL_faith (hL_comm hcomm) hL_conv

/-- Single-copy unassisted conversion `binaryCatX4 → binaryCatY4` is impossible. -/
theorem not_exactConvertible_binaryCatX4_binaryCatY4 : ¬ ExactConvertible binaryCatX4 binaryCatY4 := by
  intro hconv
  let K₁ : Experiment 2 1 := fun _ => 1
  have hK₁_faith : IsFaithfulExperiment K₁ := fun _ =>
    ⟨isPD_one 1, by simp [K₁, Matrix.trace]⟩
  have hK₁_conv : CatalyticConvertibleWith binaryCatX4 binaryCatY4 K₁ :=
    hconv.tensor (ExactConvertible.refl K₁)
  exact no_faithful_commuting_catalyst_binaryCatX4_binaryCatY4 K₁ hK₁_faith (by simp [K₁]) hK₁_conv

/-- Every 1-dimensional pairwise non-orthogonal catalyst fails to activate `binaryCatX4 → binaryCatY4`
    (hence minimum catalytic dimension is strictly `> 1`). -/
theorem no_1d_catalyst_binaryCatX4_binaryCatY4 (K : Experiment 2 1)
    (hK : IsPairwiseNonOrthogonal K) :
    ¬ CatalyticConvertibleWith binaryCatX4 binaryCatY4 K := by
  refine no_commuting_catalyst_binaryCatX4_binaryCatY4 K hK ?_
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-! ## 4. Single Non-Commuting Qubit Catalyst Activation & 1-Copy Preparation -/

/-- Ordered total-defect supply table on `{0, ..., 4}²` (`w₁ ≤ w₂`) for `binaryCatX4 ⊗ₑ binaryCatKubit`. -/
def defectSup8Ord : ℕ → ℕ → (Fin 4 × Fin 2) × (Fin 4 × Fin 2)
  | 0, 0 => ((0, 0), (0, 0))
  | 0, 1 => ((0, 0), (1, 0))
  | 0, 2 => ((0, 0), (1, 1))
  | 0, 3 => ((0, 0), (3, 0))
  | 0, _ => ((0, 0), (3, 1))
  | 1, 1 => ((1, 0), (1, 0))
  | 1, 2 => ((1, 0), (2, 0))
  | 1, 3 => ((1, 0), (2, 1))
  | 1, _ => ((0, 1), (3, 1))
  | 2, 2 => ((2, 0), (2, 0))
  | 2, 3 => ((2, 0), (3, 0))
  | 2, _ => ((2, 0), (3, 1))
  | 3, 3 => ((3, 0), (3, 0))
  | 3, _ => ((2, 1), (3, 1))
  | _, _ => ((3, 1), (3, 1))

/-- Symmetric total-defect supply map on `{0, ..., 4}²` for `binaryCatX4 ⊗ₑ binaryCatKubit`. -/
def defectSup8 (w₁ w₂ : ℕ) : (Fin 4 × Fin 2) × (Fin 4 × Fin 2) :=
  if w₁ ≤ w₂ then defectSup8Ord w₁ w₂
  else
    let p := defectSup8Ord w₂ w₁
    (p.2, p.1)

lemma defectSup8_props (w₁ w₂ : Fin 5) :
    let p := defectSup8 w₁.1 w₂.1
    (p.1.1 : ℕ) + (p.1.2 : ℕ) = w₁.1 ∧
    (p.2.1 : ℕ) + (p.2.2 : ℕ) = w₂.1 ∧
    (2 : ℝ)⁻¹ ^ 22 ≤ binaryCatBXReal p.1.1 p.2.1 * binaryCatBKReal p.1.2 p.2.2 ∧
    (w₁.1 + 1 = w₂.1 ∨ w₂.1 + 1 = w₁.1 →
      (2 : ℝ)⁻¹ ^ 7 ≤ binaryCatBXReal p.1.1 p.2.1 * binaryCatBKReal p.1.2 p.2.2) := by
  fin_cases w₁ <;> fin_cases w₂ <;>
    simp [defectSup8, defectSup8Ord, binaryCatBXReal, binaryCatBKReal, isBinaryCatalysisXOffEdge] <;>
    norm_num

/-- **Single Non-Commuting Qubit Catalyst Activation Theorem (`qubit activation §1`)**:
    The 2-dimensional non-commuting qubit catalyst `binaryCatKubit` achieves exact catalytic conversion
    `(binaryCatX4 ⊗ₑ binaryCatKubit) → (binaryCatY4 ⊗ₑ binaryCatKubit)` via an explicit finite-Kraus `CPTPMap 8 8`! -/
theorem catalyticConvertibleWith_binaryCatX4_binaryCatY4_binaryCatKubit :
    CatalyticConvertibleWith binaryCatX4 binaryCatY4 binaryCatKubit := by
  let w8 : Fin (4 * 2) → ℕ := fun u =>
    ((finProdFinEquiv.symm u).1 : ℕ) + ((finProdFinEquiv.symm u).2 : ℕ)
  let m8 : Fin (4 * 2) → ℝ := fun u =>
    binaryCatM4Vec (finProdFinEquiv.symm u).1 * binaryCatMKVec (finProdFinEquiv.symm u).2
  have hw_m : ∀ u v : Fin (4 * 2), w8 u = w8 v → m8 u = m8 v := by
    intro u v hw
    dsimp [m8]
    unfold binaryCatM4Vec binaryCatMKVec
    rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add]
    change _ / (3 : ℝ) ^ (w8 u) = _ / (3 : ℝ) ^ (w8 v)
    rw [hw]
  let R8 : Matrix (Fin (4 * 2)) (Fin (4 * 2)) ℝ := matTensorReal binaryCatBXReal binaryCatBKReal
  let Z8 : Matrix (Fin (4 * 2)) (Fin (4 * 2)) ℝ := matTensorReal binaryCatBYReal binaryCatBKReal
  have hR8_sym : ∀ i j, R8 i j = R8 j i := matTensorReal_symm binaryCatBXReal_symm binaryCatBKReal_symm
  have hZ8_sym : ∀ u v, Z8 u v = Z8 v u := matTensorReal_symm binaryCatBYReal_symm binaryCatBKReal_symm
  have hR8_diag : ∀ b : Fin (4 * 2), R8 b b = (1 : ℝ) / 8 := by
    intro b
    simp only [R8, matTensorReal_apply, binaryCatBXReal, binaryCatBKReal, Matrix.of_apply, ↓reduceIte]
    norm_num
  have hZ8_diag : ∀ a : Fin (4 * 2), Z8 a a = (1 : ℝ) / 8 := by
    intro a
    simp only [Z8, matTensorReal_apply, binaryCatBYReal, binaryCatBKReal, Matrix.of_apply, ↓reduceIte]
    norm_num
  have hdiag : ∀ a : Fin (4 * 2), (∑ b : Fin (4 * 2), choiBaseDiag w8 a b * R8 b b) = Z8 a a := by
    intro a
    simp_rw [hR8_diag, hZ8_diag]
    exact sum_choiBaseDiag_const_diag w8 ((1 : ℝ) / 8) a
  let sup8 : Fin (4 * 2) → Fin (4 * 2) → Fin (4 * 2) × Fin (4 * 2) := fun u v =>
    let p := defectSup8 (w8 u) (w8 v)
    (finProdFinEquiv p.1, finProdFinEquiv p.2)
  have hw8_lt : ∀ u : Fin (4 * 2), w8 u < 5 := by
    intro u
    have h1 := (finProdFinEquiv.symm u).1.isLt
    have h2 := (finProdFinEquiv.symm u).2.isLt
    dsimp [w8]; omega
  have hsup_all : ∀ u v : Fin (4 * 2), u < v → Z8 u v ≠ 0 →
      (w8 (sup8 u v).1 = w8 u ∧ w8 (sup8 u v).2 = w8 v) ∧
      R8 (sup8 u v).1 (sup8 u v).2 ≠ 0 ∧
      |Z8 u v / R8 (sup8 u v).1 (sup8 u v).2| ≤ 1 / (2 * ((4 * 2 : ℕ) : ℝ) ^ 2) := by
    intro u v huv_lt _
    have huv_ne : u ≠ v := ne_of_lt huv_lt
    have hpr := defectSup8_props ⟨w8 u, hw8_lt u⟩ ⟨w8 v, hw8_lt v⟩
    dsimp only [sup8, w8, R8, matTensorReal_apply] at hpr ⊢
    simp only [Equiv.symm_apply_apply]
    refine ⟨⟨hpr.1, hpr.2.1⟩, ?_, ?_⟩
    · have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 22 := by positivity
      linarith [hpr.2.2.1]
    · let ux := (finProdFinEquiv.symm u).1
      let uk := (finProdFinEquiv.symm u).2
      let vx := (finProdFinEquiv.symm v).1
      let vk := (finProdFinEquiv.symm v).2
      have hZ_nn : 0 ≤ Z8 u v := by
        dsimp [Z8, matTensorReal_apply, binaryCatBYReal, binaryCatBKReal]
        split_ifs <;> positivity
      by_cases hux : ux = vx
      · have huk : uk ≠ vk := by
          intro hk
          exact huv_ne (finProdFinEquiv.symm.injective (Prod.ext hux hk))
        have hw_adj : (ux : ℕ) + (uk : ℕ) + 1 = (vx : ℕ) + (vk : ℕ) ∨
            (vx : ℕ) + (vk : ℕ) + 1 = (ux : ℕ) + (uk : ℕ) := by
          have huk_lt := uk.isLt
          have hvk_lt := vk.isLt
          have hk_val_ne : (uk : ℕ) ≠ (vk : ℕ) := Fin.val_ne_of_ne huk
          rw [hux]
          omega
        have hR_ge := hpr.2.2.2 hw_adj
        have hZ_eq : Z8 u v = (2 : ℝ)⁻¹ ^ 18 := by
          dsimp [Z8, matTensorReal_apply, binaryCatBYReal, binaryCatBKReal]
          change (if ux = vx then (1 : ℝ) / 4 else _) *
            (if uk = vk then (1 : ℝ) / 2 else (2 : ℝ)⁻¹ ^ 16) = _
          simp only [hux, huk, ↓reduceIte]
          norm_num
        have hR_pos : (0 : ℝ) <
            binaryCatBXReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.1
              (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.1 *
            binaryCatBKReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.2
              (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.2 :=
          lt_of_lt_of_le (by positivity) hR_ge
        rw [abs_of_nonneg (div_nonneg hZ_nn (le_of_lt hR_pos)), hZ_eq]
        calc
          (2 : ℝ)⁻¹ ^ 18 /
              (binaryCatBXReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.1
                (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.1 *
               binaryCatBKReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.2
                (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.2)
              ≤ (2 : ℝ)⁻¹ ^ 18 / (2 : ℝ)⁻¹ ^ 7 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge
          _ ≤ 1 / (2 * ((4 * 2 : ℕ) : ℝ) ^ 2) := by norm_num
      · have hZ_le : Z8 u v ≤ (2 : ℝ)⁻¹ ^ 35 := by
          have hBY_le : binaryCatBYReal ux vx ≤ (2 : ℝ)⁻¹ ^ 34 := by
            unfold binaryCatBYReal
            simp only [Matrix.of_apply, hux, ↓reduceIte]
            split_ifs <;> norm_num
          have hBK_le : binaryCatBKReal uk vk ≤ (1 : ℝ) / 2 := by
            unfold binaryCatBKReal; simp only [Matrix.of_apply]; split_ifs <;> norm_num
          have hBK_nn : 0 ≤ binaryCatBKReal uk vk := by
            unfold binaryCatBKReal; simp only [Matrix.of_apply]; split_ifs <;> positivity
          calc
            Z8 u v = binaryCatBYReal ux vx * binaryCatBKReal uk vk := rfl
            _ ≤ (2 : ℝ)⁻¹ ^ 34 * ((1 : ℝ) / 2) := mul_le_mul hBY_le hBK_le hBK_nn (by positivity)
            _ = (2 : ℝ)⁻¹ ^ 35 := by norm_num
        have hR_pos : (0 : ℝ) <
            binaryCatBXReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.1
              (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.1 *
            binaryCatBKReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.2
              (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.2 :=
          lt_of_lt_of_le (by positivity) hpr.2.2.1
        rw [abs_of_nonneg (div_nonneg hZ_nn (le_of_lt hR_pos))]
        calc
          Z8 u v /
              (binaryCatBXReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.1
                (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.1 *
               binaryCatBKReal (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).1.2
                (defectSup8 ((ux : ℕ) + (uk : ℕ)) ((vx : ℕ) + (vk : ℕ))).2.2)
              ≤ (2 : ℝ)⁻¹ ^ 35 / (2 : ℝ)⁻¹ ^ 22 :=
                div_le_div₀ (by positivity) hZ_le (by positivity) hpr.2.2.1
          _ ≤ 1 / (2 * ((4 * 2 : ℕ) : ℝ) ^ 2) := by norm_num
  obtain ⟨Φ, hΦ1, hΦ0⟩ := intertwining_choi_cptp_of_pointwise_supply w8 m8 hw_m R8 Z8
    hR8_sym hZ8_sym hdiag sup8
    (fun u v hl hz => (hsup_all u v hl hz).1)
    (fun u v hl hz => (hsup_all u v hl hz).2.1)
    (fun u v hl hz => (hsup_all u v hl hz).2.2)
  refine ⟨Φ, fun l => ?_⟩
  have hM8 : diagonal (fun u : Fin (4 * 2) => (m8 u : ℂ)) = binaryCatM4 ⊗ₘ binaryCatMK :=
    diagonal_matTensor_diagonal_real binaryCatM4Vec binaryCatMKVec
  have hR8_C : R8.map Complex.ofReal = binaryCatX4 1 ⊗ₘ binaryCatKubit 1 :=
    matTensorReal_map_ofReal binaryCatBXReal binaryCatBKReal
  have hZ8_C : Z8.map Complex.ofReal = binaryCatY4 1 ⊗ₘ binaryCatKubit 1 :=
    matTensorReal_map_ofReal binaryCatBYReal binaryCatBKReal
  fin_cases l
  · change Φ.apply (binaryCatX4 0 ⊗ₘ binaryCatKubit 0) = binaryCatY4 0 ⊗ₘ binaryCatKubit 0
    rw [hM8, hR8_C, hZ8_C, matTensor_mul, matTensor_mul, matTensor_mul, matTensor_mul,
      ← binaryCatX4_row0_eq_M4_conj, ← binaryCatY4_row0_eq_M4_conj, ← binaryCatKubit_row0_eq_MK_conj] at hΦ0
    exact hΦ0
  · change Φ.apply (binaryCatX4 1 ⊗ₘ binaryCatKubit 1) = binaryCatY4 1 ⊗ₘ binaryCatKubit 1
    rwa [hR8_C, hZ8_C] at hΦ1

/-- `binaryCatX4 → binaryCatY4` is catalytically convertible (`CatalyticConvertible binaryCatX4 binaryCatY4`). -/
theorem catalyticConvertible_binaryCatX4_binaryCatY4 : CatalyticConvertible binaryCatX4 binaryCatY4 := by
  refine ⟨2, binaryCatKubit, ⟨by decide, isFaithful_binaryCatKubit.isValid, fun i j => ?_⟩,
    catalyticConvertibleWith_binaryCatX4_binaryCatY4_binaryCatKubit⟩
  by_contra hnot
  have hz : (Matrix.trace (binaryCatKubit i * binaryCatKubit j)).re = 0 :=
    le_antisymm (not_lt.mp hnot)
      (trace_mul_psd_re_nonneg (isFaithful_binaryCatKubit i).1.isPSD (isFaithful_binaryCatKubit j).1.isPSD)
  have h0 : binaryCatKubit j = 0 :=
    eq_zero_of_isPD_trace_mul_psd_re_zero (isFaithful_binaryCatKubit i).1 (isFaithful_binaryCatKubit j).1.isPSD hz
  have htr1 := (isFaithful_binaryCatKubit j).2
  rw [h0, trace_zero] at htr1
  exact zero_ne_one htr1

/-- **Single-Copy Catalyst Preparation Theorem (`qubit activation §1` at `p = 3`)**:
    A single copy of `binaryCatX4` prepares the non-commuting qubit catalyst `binaryCatKubit` via an explicit
    12-Kraus measure-and-prepare `CPTPMap 4 2` (`i ≤ 1` prepares `T₊`, `i ≥ 2` prepares `T₋`,
    without any spectral decomposition!). -/
theorem exactConvertible_binaryCatX4_binaryCatKubit : ExactConvertible binaryCatX4 binaryCatKubit := by
  let d0 : Fin 4 → ℝ := fun i => if (i : ℕ) ≤ 1 then (91 : ℝ) / 100 else (9 : ℝ) / 100
  let d1 : Fin 4 → ℝ := fun i => if (i : ℕ) ≤ 1 then (9 : ℝ) / 100 else (91 : ℝ) / 100
  let β : Fin 4 → ℝ := fun i =>
    if (i : ℕ) ≤ 1 then ((59 : ℝ) / 100) * (2 : ℝ)⁻¹ ^ 16
    else ((141 : ℝ) / 100) * (2 : ℝ)⁻¹ ^ 16
  have hd0_sub : ∀ i : Fin 4, 0 ≤ d0 i - β i := fun i => by
    fin_cases i <;> dsimp [d0, β] <;> norm_num
  have hd1_sub : ∀ i : Fin 4, 0 ≤ d1 i - β i := fun i => by
    fin_cases i <;> dsimp [d1, β] <;> norm_num
  have hβ_nn : ∀ i : Fin 4, 0 ≤ β i := fun i => by
    fin_cases i <;> dsimp [β] <;> norm_num
  let K_fam : Fin 4 × Fin 3 → Matrix (Fin 2) (Fin 4) ℂ := fun ⟨i, s⟩ =>
    match s with
    | ⟨0, _⟩ => (Real.sqrt (d0 i - β i) : ℂ) • matUnit 0 i
    | ⟨1, _⟩ => (Real.sqrt (d1 i - β i) : ℂ) • matUnit 1 i
    | ⟨2, _⟩ => (Real.sqrt (β i) : ℂ) • (matUnit 0 i + matUnit 1 i)
  have hTP_i : ∀ i : Fin 4, (∑ s : Fin 3, (K_fam (i, s))ᴴ * K_fam (i, s)) = matUnit i i := by
    intro i
    rw [Fin.sum_univ_three]
    dsimp only [K_fam]
    have h0 : ((Real.sqrt (d0 i - β i) : ℂ) • matUnit (0 : Fin 2) i)ᴴ *
        ((Real.sqrt (d0 i - β i) : ℂ) • matUnit 0 i) =
        ((d0 i - β i : ℝ) : ℂ) • matUnit i i := by
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, matUnit_mul_matUnit]
      simp only [↓reduceIte]
      congr 1; norm_cast; exact Real.mul_self_sqrt (hd0_sub i)
    have h1 : ((Real.sqrt (d1 i - β i) : ℂ) • matUnit (1 : Fin 2) i)ᴴ *
        ((Real.sqrt (d1 i - β i) : ℂ) • matUnit 1 i) =
        ((d1 i - β i : ℝ) : ℂ) • matUnit i i := by
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, matUnit_mul_matUnit]
      simp only [↓reduceIte]
      congr 1; norm_cast; exact Real.mul_self_sqrt (hd1_sub i)
    have h2 : ((Real.sqrt (β i) : ℂ) • (matUnit (0 : Fin 2) i + matUnit 1 i))ᴴ *
        ((Real.sqrt (β i) : ℂ) • (matUnit 0 i + matUnit 1 i)) =
        ((2 * β i : ℝ) : ℂ) • matUnit i i := by
      rw [conjTranspose_smul, conjTranspose_add, RCLike.star_def, Complex.conj_ofReal,
        matUnit_conjTranspose, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsq : (Real.sqrt (β i) : ℂ) * (Real.sqrt (β i) : ℂ) = (β i : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (hβ_nn i)
      rw [hsq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        matUnit_mul_matUnit, matUnit_mul_matUnit, matUnit_mul_matUnit, matUnit_mul_matUnit]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h01, h10, add_zero, zero_add]
      rw [← two_smul ℂ (matUnit i i), smul_smul]
      congr 1; push_cast; ring
    rw [h0, h1, h2, ← add_smul, ← add_smul]
    have hsum1 : ((d0 i - β i : ℝ) : ℂ) + ((d1 i - β i : ℝ) : ℂ) + ((2 * β i : ℝ) : ℂ) = 1 := by
      fin_cases i <;> dsimp [d0, d1, β] <;> norm_num
    rw [hsum1, one_smul]
  let Φ : CPTPMap 4 2 :=
    { r := 4 * 3
      K := fun p => K_fam (finProdFinEquiv.symm p)
      trace_preserving := by
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        simp_rw [hTP_i, sum_matUnit_diag] }
  have hAct_i : ∀ (ρ : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4),
      (∑ s : Fin 3, K_fam (i, s) * ρ * (K_fam (i, s))ᴴ) =
      ρ i i •
        ((d0 i : ℂ) • matUnit (0 : Fin 2) 0 +
         (β i : ℂ) • matUnit 0 1 +
         (β i : ℂ) • matUnit 1 0 +
         (d1 i : ℂ) • matUnit 1 1) := by
    intro ρ i
    rw [Fin.sum_univ_three]
    dsimp only [K_fam]
    have hs0 : ((Real.sqrt (d0 i - β i) : ℂ) • matUnit (0 : Fin 2) i) * ρ *
        ((Real.sqrt (d0 i - β i) : ℂ) • matUnit (0 : Fin 2) i)ᴴ =
        ρ i i • (((d0 i - β i : ℝ) : ℂ) • matUnit (0 : Fin 2) (0 : Fin 2)) := by
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, matUnit_sandwich,
        smul_smul, smul_smul]
      congr 1
      have hsq : (Real.sqrt (d0 i - β i) : ℂ) * (Real.sqrt (d0 i - β i) : ℂ) =
          ((d0 i - β i : ℝ) : ℂ) := by norm_cast; exact Real.mul_self_sqrt (hd0_sub i)
      rw [hsq, mul_comm]
    have hs1 : ((Real.sqrt (d1 i - β i) : ℂ) • matUnit (1 : Fin 2) i) * ρ *
        ((Real.sqrt (d1 i - β i) : ℂ) • matUnit (1 : Fin 2) i)ᴴ =
        ρ i i • (((d1 i - β i : ℝ) : ℂ) • matUnit (1 : Fin 2) (1 : Fin 2)) := by
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, matUnit_sandwich,
        smul_smul, smul_smul]
      congr 1
      have hsq : (Real.sqrt (d1 i - β i) : ℂ) * (Real.sqrt (d1 i - β i) : ℂ) =
          ((d1 i - β i : ℝ) : ℂ) := by norm_cast; exact Real.mul_self_sqrt (hd1_sub i)
      rw [hsq, mul_comm]
    have hs2 : ((Real.sqrt (β i) : ℂ) • (matUnit (0 : Fin 2) i + matUnit (1 : Fin 2) i)) * ρ *
        ((Real.sqrt (β i) : ℂ) • (matUnit (0 : Fin 2) i + matUnit (1 : Fin 2) i))ᴴ =
        ρ i i • ((β i : ℂ) •
          (matUnit (0 : Fin 2) 0 + matUnit 0 1 + matUnit 1 0 + matUnit 1 1)) := by
      rw [conjTranspose_smul, conjTranspose_add, RCLike.star_def, Complex.conj_ofReal,
        matUnit_conjTranspose, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsq : (Real.sqrt (β i) : ℂ) * (Real.sqrt (β i) : ℂ) = (β i : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (hβ_nn i)
      rw [hsq, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        matUnit_sandwich, matUnit_sandwich, matUnit_sandwich, matUnit_sandwich]
      simp only [smul_add, smul_smul, mul_comm (β i : ℂ) (ρ i i)]
      abel
    rw [hs0, hs1, hs2, ← smul_add, ← smul_add]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [matUnit_apply]
  refine ⟨Φ, fun l => ?_⟩
  unfold CPTPMap.apply
  dsimp only [Φ]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp_rw [hAct_i]
  fin_cases l <;>
  · ext a b
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp [binaryCatX4, binaryCatKubit, binaryCatAXReal, binaryCatBXReal, binaryCatAKReal, binaryCatBKReal,
        d0, d1, β, matUnit_apply] <;>
      norm_num

/-! ## 5. Multi-Copy Unassisted Self-Healing (`n ≥ 2`) & Catalytic Dimension Jump -/

/-- Ordered total-defect supply table on `{0, ..., 6}²` (`w₁ ≤ w₂`, `w₂ - w₁ ≤ 4`)
    for 2-copy unassisted conversion `binaryCatX4 ⊗ₑ binaryCatX4 → binaryCatY4 ⊗ₑ binaryCatY4`. -/
def defectSup16Ord : ℕ → ℕ → (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
  -- diff = 0
  | 0, 0 => ((0, 0), (0, 0))
  | 1, 1 => ((0, 1), (0, 1))
  | 2, 2 => ((1, 1), (1, 1))
  | 3, 3 => ((1, 2), (1, 2))
  | 4, 4 => ((2, 2), (2, 2))
  | 5, 5 => ((2, 3), (2, 3))
  | 6, 6 => ((3, 3), (3, 3))
  -- diff = 1
  | 0, 1 => ((0, 0), (0, 1))
  | 1, 2 => ((0, 1), (1, 1))
  | 2, 3 => ((1, 1), (1, 2))
  | 3, 4 => ((1, 2), (2, 2))
  | 4, 5 => ((2, 2), (2, 3))
  | 5, 6 => ((2, 3), (3, 3))
  -- diff = 2
  | 0, 2 => ((0, 0), (1, 1))
  | 1, 3 => ((0, 1), (1, 2))
  | 2, 4 => ((1, 1), (2, 2))
  | 3, 5 => ((1, 2), (2, 3))
  | 4, 6 => ((2, 2), (3, 3))
  -- diff = 3 (`0→3` plus diagonal!)
  | 0, 3 => ((0, 0), (3, 0))
  | 1, 4 => ((0, 1), (3, 1))
  | 2, 5 => ((0, 2), (3, 2))
  | 3, 6 => ((0, 3), (3, 3))
  -- diff = 4 (`0→3` plus `0→1`, `1→2`, `2→3`!)
  | 0, 4 => ((0, 0), (3, 1))
  | 1, 5 => ((0, 1), (3, 2))
  | 2, 6 => ((0, 2), (3, 3))
  -- fallback (unused for `|w₂ - w₁| ≤ 4`)
  | _, _ => ((0, 0), (0, 0))

/-- Symmetric total-defect supply map for 2-copy conversion on `{0, ..., 6}²`. -/
def defectSup16 (w₁ w₂ : ℕ) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if w₁ ≤ w₂ then defectSup16Ord w₁ w₂
  else
    let p := defectSup16Ord w₂ w₁
    (p.2, p.1)

lemma defectSup16_props (w₁ w₂ : Fin 7) (hdiff : w₁.1 ≤ w₂.1 + 4 ∧ w₂.1 ≤ w₁.1 + 4) :
    let p := defectSup16 w₁.1 w₂.1
    (p.1.1 : ℕ) + (p.1.2 : ℕ) = w₁.1 ∧
    (p.2.1 : ℕ) + (p.2.2 : ℕ) = w₂.1 ∧
    (2 : ℝ)⁻¹ ^ 12 ≤ binaryCatBXReal p.1.1 p.2.1 * binaryCatBXReal p.1.2 p.2.2 := by
  fin_cases w₁ <;> fin_cases w₂ <;>
  · dsimp at hdiff ⊢
    first
    | omega
    | (simp [defectSup16, defectSup16Ord, binaryCatBXReal, isBinaryCatalysisXOffEdge]; norm_num)

lemma binaryCatBYReal_diff_le_two {a b : Fin 4} (h : binaryCatBYReal a b ≠ 0) :
    (a : ℕ) ≤ (b : ℕ) + 2 ∧ (b : ℕ) ≤ (a : ℕ) + 2 := by
  fin_cases a <;> fin_cases b <;>
  · dsimp at h ⊢
    first
    | omega
    | (exfalso; apply h; norm_num [binaryCatBYReal, isBinaryCatalysisYOffEdge])

lemma exactConvertible_binaryCatX4_pair :
    ExactConvertible (binaryCatX4 ⊗ₑ binaryCatX4) (binaryCatY4 ⊗ₑ binaryCatY4) := by
  let w16 : Fin (4 * 4) → ℕ := fun u =>
    ((finProdFinEquiv.symm u).1 : ℕ) + ((finProdFinEquiv.symm u).2 : ℕ)
  let m16 : Fin (4 * 4) → ℝ := fun u =>
    binaryCatM4Vec (finProdFinEquiv.symm u).1 * binaryCatM4Vec (finProdFinEquiv.symm u).2
  have hw_m : ∀ u v : Fin (4 * 4), w16 u = w16 v → m16 u = m16 v := by
    intro u v hw
    dsimp [m16]
    rw [binaryCatM4Vec_mul, binaryCatM4Vec_mul]
    change _ / (3 : ℝ) ^ (w16 u) = _ / (3 : ℝ) ^ (w16 v)
    rw [hw]
  let R16 := matTensorReal binaryCatBXReal binaryCatBXReal
  let Z16 := matTensorReal binaryCatBYReal binaryCatBYReal
  have hR_sym : ∀ i j, R16 i j = R16 j i := matTensorReal_symm binaryCatBXReal_symm binaryCatBXReal_symm
  have hZ_sym : ∀ u v, Z16 u v = Z16 v u := matTensorReal_symm binaryCatBYReal_symm binaryCatBYReal_symm
  have hR_diag : ∀ b : Fin (4 * 4), R16 b b = (1 : ℝ) / 16 := by
    intro b; simp only [R16, matTensorReal_apply, binaryCatBXReal, Matrix.of_apply, ↓reduceIte]; norm_num
  have hZ_diag : ∀ a : Fin (4 * 4), Z16 a a = (1 : ℝ) / 16 := by
    intro a; simp only [Z16, matTensorReal_apply, binaryCatBYReal, Matrix.of_apply, ↓reduceIte]; norm_num
  have hdiag : ∀ a : Fin (4 * 4), (∑ b : Fin (4 * 4), choiBaseDiag w16 a b * R16 b b) = Z16 a a := by
    intro a; simp_rw [hR_diag, hZ_diag]; exact sum_choiBaseDiag_const_diag w16 ((1 : ℝ) / 16) a
  let sup16 : Fin (4 * 4) → Fin (4 * 4) → Fin (4 * 4) × Fin (4 * 4) := fun u v =>
    let p := defectSup16 (w16 u) (w16 v)
    (finProdFinEquiv p.1, finProdFinEquiv p.2)
  have hw16_lt : ∀ u : Fin (4 * 4), w16 u < 7 := by
    intro u
    have h1 := (finProdFinEquiv.symm u).1.isLt
    have h2 := (finProdFinEquiv.symm u).2.isLt
    dsimp [w16]; omega
  have hsup_all : ∀ u v : Fin (4 * 4), u < v → Z16 u v ≠ 0 →
      (w16 (sup16 u v).1 = w16 u ∧ w16 (sup16 u v).2 = w16 v) ∧
      R16 (sup16 u v).1 (sup16 u v).2 ≠ 0 ∧
      |Z16 u v / R16 (sup16 u v).1 (sup16 u v).2| ≤
        1 / (2 * ((4 * 4 : ℕ) : ℝ) ^ 2) := by
    intro u v huv_lt hZ_nz
    have huv_ne : u ≠ v := ne_of_lt huv_lt
    let u₁ := (finProdFinEquiv.symm u).1
    let u₂ := (finProdFinEquiv.symm u).2
    let v₁ := (finProdFinEquiv.symm v).1
    let v₂ := (finProdFinEquiv.symm v).2
    have hY1_nz : binaryCatBYReal u₁ v₁ ≠ 0 := fun h0 => hZ_nz (by simp [Z16, u₁, v₁, h0])
    have hY2_nz : binaryCatBYReal u₂ v₂ ≠ 0 := fun h0 => hZ_nz (by simp [Z16, u₂, v₂, h0])
    have hd1 := binaryCatBYReal_diff_le_two hY1_nz
    have hd2 := binaryCatBYReal_diff_le_two hY2_nz
    have hdiff : w16 u ≤ w16 v + 4 ∧ w16 v ≤ w16 u + 4 := by
      dsimp [w16, u₁, u₂, v₁, v₂] at hd1 hd2 ⊢; omega
    have hpr := defectSup16_props ⟨w16 u, hw16_lt u⟩ ⟨w16 v, hw16_lt v⟩ hdiff
    dsimp only [sup16, w16, R16, matTensorReal_apply] at hpr ⊢
    simp only [Equiv.symm_apply_apply]
    have hR_pos : (0 : ℝ) <
        binaryCatBXReal (defectSup16 (w16 u) (w16 v)).1.1 (defectSup16 (w16 u) (w16 v)).2.1 *
        binaryCatBXReal (defectSup16 (w16 u) (w16 v)).1.2 (defectSup16 (w16 u) (w16 v)).2.2 :=
      lt_of_lt_of_le (by positivity) hpr.2.2
    refine ⟨⟨hpr.1, hpr.2.1⟩, ne_of_gt hR_pos, ?_⟩
    have hZ_nn : 0 ≤ Z16 u v := by
      dsimp [Z16, matTensorReal_apply, binaryCatBYReal]; split_ifs <;> positivity
    have hZ_le : Z16 u v ≤ (2 : ℝ)⁻¹ ^ 36 := by
      have hne12 : u₁ ≠ v₁ ∨ u₂ ≠ v₂ := by
        by_cases h1 : u₁ = v₁
        · right
          intro h2
          exact huv_ne (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        · exact Or.inl h1
      have hBY_le_quarter : ∀ a b : Fin 4, binaryCatBYReal a b ≤ (1 : ℝ) / 4 := by
        intro a b; unfold binaryCatBYReal; simp only [Matrix.of_apply]; split_ifs <;> norm_num
      have hBY_nn : ∀ a b : Fin 4, 0 ≤ binaryCatBYReal a b := by
        intro a b; unfold binaryCatBYReal; simp only [Matrix.of_apply]; split_ifs <;> positivity
      rcases hne12 with h1 | h2
      · have hoff : binaryCatBYReal u₁ v₁ ≤ (2 : ℝ)⁻¹ ^ 34 := by
          unfold binaryCatBYReal; simp only [Matrix.of_apply, h1, ↓reduceIte]; split_ifs <;> norm_num
        calc
          Z16 u v = binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂ := rfl
          _ ≤ (2 : ℝ)⁻¹ ^ 34 * ((1 : ℝ) / 4) :=
                mul_le_mul hoff (hBY_le_quarter u₂ v₂) (hBY_nn u₂ v₂) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ 36 := by norm_num
      · have hoff : binaryCatBYReal u₂ v₂ ≤ (2 : ℝ)⁻¹ ^ 34 := by
          unfold binaryCatBYReal; simp only [Matrix.of_apply, h2, ↓reduceIte]; split_ifs <;> norm_num
        calc
          Z16 u v = binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂ := rfl
          _ ≤ ((1 : ℝ) / 4) * (2 : ℝ)⁻¹ ^ 34 :=
                mul_le_mul (hBY_le_quarter u₁ v₁) hoff (hBY_nn u₂ v₂) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ 36 := by norm_num
    rw [abs_of_nonneg (div_nonneg hZ_nn (le_of_lt hR_pos))]
    calc
      Z16 u v /
          (binaryCatBXReal (defectSup16 (w16 u) (w16 v)).1.1 (defectSup16 (w16 u) (w16 v)).2.1 *
           binaryCatBXReal (defectSup16 (w16 u) (w16 v)).1.2 (defectSup16 (w16 u) (w16 v)).2.2)
          ≤ (2 : ℝ)⁻¹ ^ 36 / (2 : ℝ)⁻¹ ^ 12 :=
            div_le_div₀ (by positivity) hZ_le (by positivity) hpr.2.2
      _ ≤ 1 / (2 * ((4 * 4 : ℕ) : ℝ) ^ 2) := by norm_num
  obtain ⟨Φ, hΦ1, hΦ0⟩ := intertwining_choi_cptp_of_pointwise_supply w16 m16 hw_m R16 Z16
    hR_sym hZ_sym hdiag sup16
    (fun u v hl hz => (hsup_all u v hl hz).1)
    (fun u v hl hz => (hsup_all u v hl hz).2.1)
    (fun u v hl hz => (hsup_all u v hl hz).2.2)
  refine ⟨Φ, fun l => ?_⟩
  have hM16 : diagonal (fun u : Fin (4 * 4) => (m16 u : ℂ)) = binaryCatM4 ⊗ₘ binaryCatM4 :=
    diagonal_matTensor_diagonal_real binaryCatM4Vec binaryCatM4Vec
  have hR_C : R16.map Complex.ofReal = binaryCatX4 1 ⊗ₘ binaryCatX4 1 :=
    matTensorReal_map_ofReal binaryCatBXReal binaryCatBXReal
  have hZ_C : Z16.map Complex.ofReal = binaryCatY4 1 ⊗ₘ binaryCatY4 1 :=
    matTensorReal_map_ofReal binaryCatBYReal binaryCatBYReal
  fin_cases l
  · change Φ.apply (binaryCatX4 0 ⊗ₘ binaryCatX4 0) = binaryCatY4 0 ⊗ₘ binaryCatY4 0
    rw [hM16, hR_C, hZ_C, matTensor_mul, matTensor_mul, matTensor_mul, matTensor_mul,
      ← binaryCatX4_row0_eq_M4_conj, ← binaryCatY4_row0_eq_M4_conj] at hΦ0
    exact hΦ0
  · change Φ.apply (binaryCatX4 1 ⊗ₘ binaryCatX4 1) = binaryCatY4 1 ⊗ₘ binaryCatY4 1
    rwa [hR_C, hZ_C] at hΦ1

/-- Ordered total-defect supply table on `{0, ..., 9}²` (`w₁ ≤ w₂`, `w₂ - w₁ ≤ 6`)
    for 3-copy unassisted conversion `(binaryCatX4 ⊗ₑ binaryCatX4) ⊗ₑ binaryCatX4 → (binaryCatY4 ⊗ₑ binaryCatY4) ⊗ₑ binaryCatY4`. -/
def defectSup64Ord (w₁ w₂ : ℕ) : ((Fin 4 × Fin 4) × Fin 4) × ((Fin 4 × Fin 4) × Fin 4) :=
  if w₂ ≤ w₁ + 4 then
    if w₂ ≤ 6 then
      let p := defectSup16Ord w₁ w₂
      ((p.1, 0), (p.2, 0))
    else
      let p := defectSup16Ord (w₁ - 3) (w₂ - 3)
      ((p.1, 3), (p.2, 3))
  else if w₂ = w₁ + 5 then
    match w₁ with
    | 0 => (((0, 0), 0), ((1, 1), 3))
    | 1 => (((0, 1), 0), ((1, 2), 3))
    | 2 => (((1, 1), 0), ((2, 2), 3))
    | 3 => (((1, 2), 0), ((2, 3), 3))
    | _ => (((2, 2), 0), ((3, 3), 3))
  else
    let c : Fin 4 := ⟨min w₁ 3, by omega⟩
    (((0, 0), c), ((3, 3), c))

/-- Symmetric total-defect supply map for 3-copy conversion on `{0, ..., 9}²`. -/
def defectSup64 (w₁ w₂ : ℕ) : ((Fin 4 × Fin 4) × Fin 4) × ((Fin 4 × Fin 4) × Fin 4) :=
  if w₁ ≤ w₂ then defectSup64Ord w₁ w₂
  else
    let p := defectSup64Ord w₂ w₁
    (p.2, p.1)

lemma defectSup64Ord_props (w₁ w₂ : ℕ) (hw₂ : w₂ < 10) (hle : w₁ ≤ w₂) (hdiff : w₂ ≤ w₁ + 6) :
    let p := defectSup64Ord w₁ w₂
    (p.1.1.1 : ℕ) + (p.1.1.2 : ℕ) + (p.1.2 : ℕ) = w₁ ∧
    (p.2.1.1 : ℕ) + (p.2.1.2 : ℕ) + (p.2.2 : ℕ) = w₂ ∧
    (2 : ℝ)⁻¹ ^ 18 ≤
      binaryCatBXReal p.1.1.1 p.2.1.1 * binaryCatBXReal p.1.1.2 p.2.1.2 * binaryCatBXReal p.1.2 p.2.2 := by
  dsimp only
  by_cases h4 : w₂ ≤ w₁ + 4
  · by_cases h6 : w₂ ≤ 6
    · have hp := defectSup16_props ⟨w₁, by omega⟩ ⟨w₂, by omega⟩ ⟨by dsimp; omega, h4⟩
      dsimp [defectSup16] at hp
      simp only [hle, ↓reduceIte] at hp
      unfold defectSup64Ord
      simp only [h4, h6, ↓reduceIte]
      have h00 : binaryCatBXReal 0 0 = (1 : ℝ) / 4 := by norm_num [binaryCatBXReal]
      refine ⟨by omega, by omega, ?_⟩
      rw [h00]
      linarith [hp.2.2]
    · have hle' : w₁ - 3 ≤ w₂ - 3 := by omega
      have hp := defectSup16_props ⟨w₁ - 3, by omega⟩ ⟨w₂ - 3, by omega⟩
        ⟨by dsimp; omega, by dsimp; omega⟩
      dsimp [defectSup16] at hp
      simp only [hle', ↓reduceIte] at hp
      unfold defectSup64Ord
      simp only [h4, h6, ↓reduceIte]
      have h33 : binaryCatBXReal 3 3 = (1 : ℝ) / 4 := by norm_num [binaryCatBXReal]
      refine ⟨by omega, by omega, ?_⟩
      rw [h33]
      linarith [hp.2.2]
  · by_cases h5 : w₂ = w₁ + 5
    · subst h5
      rcases (by omega : w₁ = 0 ∨ w₁ = 1 ∨ w₁ = 2 ∨ w₁ = 3 ∨ w₁ = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp [defectSup64Ord, binaryCatBXReal, isBinaryCatalysisXOffEdge] <;>
        norm_num
    · have h6eq : w₂ = w₁ + 6 := by omega
      subst h6eq
      rcases (by omega : w₁ = 0 ∨ w₁ = 1 ∨ w₁ = 2 ∨ w₁ = 3) with
        rfl | rfl | rfl | rfl <;>
        simp [defectSup64Ord, binaryCatBXReal, isBinaryCatalysisXOffEdge] <;>
        norm_num

lemma defectSup64_props (w₁ w₂ : ℕ) (hw₁ : w₁ < 10) (hw₂ : w₂ < 10)
    (hdiff : w₁ ≤ w₂ + 6 ∧ w₂ ≤ w₁ + 6) :
    let p := defectSup64 w₁ w₂
    (p.1.1.1 : ℕ) + (p.1.1.2 : ℕ) + (p.1.2 : ℕ) = w₁ ∧
    (p.2.1.1 : ℕ) + (p.2.1.2 : ℕ) + (p.2.2 : ℕ) = w₂ ∧
    (2 : ℝ)⁻¹ ^ 18 ≤
      binaryCatBXReal p.1.1.1 p.2.1.1 * binaryCatBXReal p.1.1.2 p.2.1.2 * binaryCatBXReal p.1.2 p.2.2 := by
  unfold defectSup64
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    exact defectSup64Ord_props w₁ w₂ hw₂ hle hdiff.2
  · simp only [hle, ↓reduceIte]
    have hpr := defectSup64Ord_props w₂ w₁ hw₁ (by omega) hdiff.1
    refine ⟨hpr.2.1, hpr.1, ?_⟩
    dsimp only at hpr ⊢
    rw [binaryCatBXReal_symm, binaryCatBXReal_symm (defectSup64Ord w₂ w₁).2.1.2,
      binaryCatBXReal_symm (defectSup64Ord w₂ w₁).2.2]
    exact hpr.2.2

lemma exactConvertible_binaryCatX4_triple :
    ExactConvertible ((binaryCatX4 ⊗ₑ binaryCatX4) ⊗ₑ binaryCatX4) ((binaryCatY4 ⊗ₑ binaryCatY4) ⊗ₑ binaryCatY4) := by
  let w64 : Fin (4 * 4 * 4) → ℕ := fun u =>
    let pq := finProdFinEquiv.symm u
    let ab := finProdFinEquiv.symm pq.1
    (ab.1 : ℕ) + (ab.2 : ℕ) + (pq.2 : ℕ)
  let m64 : Fin (4 * 4 * 4) → ℝ := fun u =>
    let pq := finProdFinEquiv.symm u
    let ab := finProdFinEquiv.symm pq.1
    (binaryCatM4Vec ab.1 * binaryCatM4Vec ab.2) * binaryCatM4Vec pq.2
  have hw_m : ∀ u v : Fin (4 * 4 * 4), w64 u = w64 v → m64 u = m64 v := by
    intro u v hw
    let c : ℝ := Real.sqrt ((729 : ℝ) / 205)
    have hform : ∀ x : Fin (4 * 4 * 4), m64 x = (c * c * c) / (3 : ℝ) ^ (w64 x) := by
      intro x
      dsimp [m64, w64, c]
      unfold binaryCatM4Vec
      rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add]
    rw [hform u, hform v, hw]
  let R16 := matTensorReal binaryCatBXReal binaryCatBXReal
  let Z16 := matTensorReal binaryCatBYReal binaryCatBYReal
  let tensorCube := matTensorReal R16 binaryCatBXReal
  let Z64 := matTensorReal Z16 binaryCatBYReal
  have hR_sym : ∀ i j, tensorCube i j = tensorCube j i :=
    matTensorReal_symm (matTensorReal_symm binaryCatBXReal_symm binaryCatBXReal_symm) binaryCatBXReal_symm
  have hZ_sym : ∀ u v, Z64 u v = Z64 v u :=
    matTensorReal_symm (matTensorReal_symm binaryCatBYReal_symm binaryCatBYReal_symm) binaryCatBYReal_symm
  have hR_diag : ∀ b : Fin (4 * 4 * 4), tensorCube b b = (1 : ℝ) / 64 := by
    intro b
    simp only [tensorCube, R16, matTensorReal_apply, binaryCatBXReal, Matrix.of_apply, ↓reduceIte]
    norm_num
  have hZ_diag : ∀ a : Fin (4 * 4 * 4), Z64 a a = (1 : ℝ) / 64 := by
    intro a
    simp only [Z64, Z16, matTensorReal_apply, binaryCatBYReal, Matrix.of_apply, ↓reduceIte]
    norm_num
  have hdiag : ∀ a : Fin (4 * 4 * 4),
      (∑ b : Fin (4 * 4 * 4), choiBaseDiag w64 a b * tensorCube b b) = Z64 a a := by
    intro a; simp_rw [hR_diag, hZ_diag]; exact sum_choiBaseDiag_const_diag w64 ((1 : ℝ) / 64) a
  let pack3 : (Fin 4 × Fin 4) × Fin 4 → Fin (4 * 4 * 4) := fun t =>
    finProdFinEquiv (finProdFinEquiv t.1, t.2)
  let sup64 : Fin (4 * 4 * 4) → Fin (4 * 4 * 4) → Fin (4 * 4 * 4) × Fin (4 * 4 * 4) := fun u v =>
    let p := defectSup64 (w64 u) (w64 v)
    (pack3 p.1, pack3 p.2)
  have hw64_lt : ∀ u : Fin (4 * 4 * 4), w64 u < 10 := by
    intro u
    have h1 := (finProdFinEquiv.symm (finProdFinEquiv.symm u).1).1.isLt
    have h2 := (finProdFinEquiv.symm (finProdFinEquiv.symm u).1).2.isLt
    have h3 := (finProdFinEquiv.symm u).2.isLt
    dsimp [w64]; omega
  have hsup_all : ∀ u v : Fin (4 * 4 * 4), u < v → Z64 u v ≠ 0 →
      (w64 (sup64 u v).1 = w64 u ∧ w64 (sup64 u v).2 = w64 v) ∧
      tensorCube (sup64 u v).1 (sup64 u v).2 ≠ 0 ∧
      |Z64 u v / tensorCube (sup64 u v).1 (sup64 u v).2| ≤
        1 / (2 * ((4 * 4 * 4 : ℕ) : ℝ) ^ 2) := by
    intro u v huv_lt hZ_nz
    have huv_ne : u ≠ v := ne_of_lt huv_lt
    let u₁ := (finProdFinEquiv.symm (finProdFinEquiv.symm u).1).1
    let u₂ := (finProdFinEquiv.symm (finProdFinEquiv.symm u).1).2
    let u₃ := (finProdFinEquiv.symm u).2
    let v₁ := (finProdFinEquiv.symm (finProdFinEquiv.symm v).1).1
    let v₂ := (finProdFinEquiv.symm (finProdFinEquiv.symm v).1).2
    let v₃ := (finProdFinEquiv.symm v).2
    have hZ_prod : Z64 u v = binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂ * binaryCatBYReal u₃ v₃ := rfl
    have hY1_nz : binaryCatBYReal u₁ v₁ ≠ 0 := fun h0 => hZ_nz (by rw [hZ_prod, h0]; ring)
    have hY2_nz : binaryCatBYReal u₂ v₂ ≠ 0 := fun h0 => hZ_nz (by rw [hZ_prod, h0]; ring)
    have hY3_nz : binaryCatBYReal u₃ v₃ ≠ 0 := fun h0 => hZ_nz (by rw [hZ_prod, h0]; ring)
    have hd1 := binaryCatBYReal_diff_le_two hY1_nz
    have hd2 := binaryCatBYReal_diff_le_two hY2_nz
    have hd3 := binaryCatBYReal_diff_le_two hY3_nz
    have hdiff : w64 u ≤ w64 v + 6 ∧ w64 v ≤ w64 u + 6 := by
      dsimp [w64, u₁, u₂, u₃, v₁, v₂, v₃] at hd1 hd2 hd3 ⊢; omega
    have hpr := defectSup64_props (w64 u) (w64 v) (hw64_lt u) (hw64_lt v) hdiff
    dsimp only [sup64, pack3, w64, tensorCube, R16, matTensorReal_apply] at hpr ⊢
    simp only [Equiv.symm_apply_apply]
    have hR_pos : (0 : ℝ) <
        binaryCatBXReal (defectSup64 (w64 u) (w64 v)).1.1.1 (defectSup64 (w64 u) (w64 v)).2.1.1 *
        binaryCatBXReal (defectSup64 (w64 u) (w64 v)).1.1.2 (defectSup64 (w64 u) (w64 v)).2.1.2 *
        binaryCatBXReal (defectSup64 (w64 u) (w64 v)).1.2 (defectSup64 (w64 u) (w64 v)).2.2 :=
      lt_of_lt_of_le (by positivity) hpr.2.2
    refine ⟨⟨hpr.1, hpr.2.1⟩, ne_of_gt hR_pos, ?_⟩
    have hBY_le_quarter : ∀ a b : Fin 4, binaryCatBYReal a b ≤ (1 : ℝ) / 4 := by
      intro a b; unfold binaryCatBYReal; simp only [Matrix.of_apply]; split_ifs <;> norm_num
    have hBY_nn : ∀ a b : Fin 4, 0 ≤ binaryCatBYReal a b := by
      intro a b; unfold binaryCatBYReal; simp only [Matrix.of_apply]; split_ifs <;> positivity
    have hZ_nn : 0 ≤ Z64 u v := by
      rw [hZ_prod]
      exact mul_nonneg (mul_nonneg (hBY_nn u₁ v₁) (hBY_nn u₂ v₂)) (hBY_nn u₃ v₃)
    have hZ_le : Z64 u v ≤ (2 : ℝ)⁻¹ ^ 38 := by
      have hne123 : u₁ ≠ v₁ ∨ u₂ ≠ v₂ ∨ u₃ ≠ v₃ := by
        by_cases h1 : u₁ = v₁
        · by_cases h2 : u₂ = v₂
          · right; right
            intro h3
            apply huv_ne
            apply finProdFinEquiv.symm.injective
            refine Prod.ext ?_ h3
            exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
          · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
      rcases hne123 with h1 | h2 | h3
      · have hoff : binaryCatBYReal u₁ v₁ ≤ (2 : ℝ)⁻¹ ^ 34 := by
          unfold binaryCatBYReal; simp only [Matrix.of_apply, h1, ↓reduceIte]; split_ifs <;> norm_num
        have h12 : binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂ ≤ (2 : ℝ)⁻¹ ^ 34 * ((1 : ℝ) / 4) :=
          mul_le_mul hoff (hBY_le_quarter u₂ v₂) (hBY_nn u₂ v₂) (by positivity)
        calc
          Z64 u v = (binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂) * binaryCatBYReal u₃ v₃ := hZ_prod
          _ ≤ ((2 : ℝ)⁻¹ ^ 34 * ((1 : ℝ) / 4)) * ((1 : ℝ) / 4) :=
                mul_le_mul h12 (hBY_le_quarter u₃ v₃) (hBY_nn u₃ v₃) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ 38 := by norm_num
      · have hoff : binaryCatBYReal u₂ v₂ ≤ (2 : ℝ)⁻¹ ^ 34 := by
          unfold binaryCatBYReal; simp only [Matrix.of_apply, h2, ↓reduceIte]; split_ifs <;> norm_num
        have h12 : binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂ ≤ ((1 : ℝ) / 4) * (2 : ℝ)⁻¹ ^ 34 :=
          mul_le_mul (hBY_le_quarter u₁ v₁) hoff (hBY_nn u₂ v₂) (by positivity)
        calc
          Z64 u v = (binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂) * binaryCatBYReal u₃ v₃ := hZ_prod
          _ ≤ (((1 : ℝ) / 4) * (2 : ℝ)⁻¹ ^ 34) * ((1 : ℝ) / 4) :=
                mul_le_mul h12 (hBY_le_quarter u₃ v₃) (hBY_nn u₃ v₃) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ 38 := by norm_num
      · have hoff : binaryCatBYReal u₃ v₃ ≤ (2 : ℝ)⁻¹ ^ 34 := by
          unfold binaryCatBYReal; simp only [Matrix.of_apply, h3, ↓reduceIte]; split_ifs <;> norm_num
        have h12 : binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂ ≤ ((1 : ℝ) / 4) * ((1 : ℝ) / 4) :=
          mul_le_mul (hBY_le_quarter u₁ v₁) (hBY_le_quarter u₂ v₂) (hBY_nn u₂ v₂) (by positivity)
        calc
          Z64 u v = (binaryCatBYReal u₁ v₁ * binaryCatBYReal u₂ v₂) * binaryCatBYReal u₃ v₃ := hZ_prod
          _ ≤ (((1 : ℝ) / 4) * ((1 : ℝ) / 4)) * (2 : ℝ)⁻¹ ^ 34 :=
                mul_le_mul h12 hoff (hBY_nn u₃ v₃) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ 38 := by norm_num
    rw [abs_of_nonneg (div_nonneg hZ_nn (le_of_lt hR_pos))]
    calc
      Z64 u v /
          (binaryCatBXReal (defectSup64 (w64 u) (w64 v)).1.1.1 (defectSup64 (w64 u) (w64 v)).2.1.1 *
           binaryCatBXReal (defectSup64 (w64 u) (w64 v)).1.1.2 (defectSup64 (w64 u) (w64 v)).2.1.2 *
           binaryCatBXReal (defectSup64 (w64 u) (w64 v)).1.2 (defectSup64 (w64 u) (w64 v)).2.2)
          ≤ (2 : ℝ)⁻¹ ^ 38 / (2 : ℝ)⁻¹ ^ 18 :=
            div_le_div₀ (by positivity) hZ_le (by positivity) hpr.2.2
      _ ≤ 1 / (2 * ((4 * 4 * 4 : ℕ) : ℝ) ^ 2) := by norm_num
  obtain ⟨Φ, hΦ1, hΦ0⟩ := intertwining_choi_cptp_of_pointwise_supply w64 m64 hw_m tensorCube Z64
    hR_sym hZ_sym hdiag sup64
    (fun u v hl hz => (hsup_all u v hl hz).1)
    (fun u v hl hz => (hsup_all u v hl hz).2.1)
    (fun u v hl hz => (hsup_all u v hl hz).2.2)
  refine ⟨Φ, fun l => ?_⟩
  let m16 : Fin (4 * 4) → ℝ := fun p =>
    binaryCatM4Vec (finProdFinEquiv.symm p).1 * binaryCatM4Vec (finProdFinEquiv.symm p).2
  have hM64 : diagonal (fun u : Fin (4 * 4 * 4) => (m64 u : ℂ)) = (binaryCatM4 ⊗ₘ binaryCatM4) ⊗ₘ binaryCatM4 := by
    calc
      diagonal (fun u : Fin (4 * 4 * 4) => (m64 u : ℂ))
          = diagonal (fun p : Fin (4 * 4) => (m16 p : ℂ)) ⊗ₘ binaryCatM4 :=
            diagonal_matTensor_diagonal_real m16 binaryCatM4Vec
      _ = (binaryCatM4 ⊗ₘ binaryCatM4) ⊗ₘ binaryCatM4 := by
            rw [diagonal_matTensor_diagonal_real binaryCatM4Vec binaryCatM4Vec]; rfl
  have hR_C : tensorCube.map Complex.ofReal = (binaryCatX4 1 ⊗ₘ binaryCatX4 1) ⊗ₘ binaryCatX4 1 := by
    rw [matTensorReal_map_ofReal, matTensorReal_map_ofReal]; rfl
  have hZ_C : Z64.map Complex.ofReal = (binaryCatY4 1 ⊗ₘ binaryCatY4 1) ⊗ₘ binaryCatY4 1 := by
    rw [matTensorReal_map_ofReal, matTensorReal_map_ofReal]; rfl
  fin_cases l
  · change Φ.apply ((binaryCatX4 0 ⊗ₘ binaryCatX4 0) ⊗ₘ binaryCatX4 0) = (binaryCatY4 0 ⊗ₘ binaryCatY4 0) ⊗ₘ binaryCatY4 0
    rw [hM64, hR_C, hZ_C, matTensor_mul, matTensor_mul, matTensor_mul, matTensor_mul,
      matTensor_mul, matTensor_mul, matTensor_mul, matTensor_mul,
      ← binaryCatX4_row0_eq_M4_conj, ← binaryCatY4_row0_eq_M4_conj] at hΦ0
    exact hΦ0
  · change Φ.apply ((binaryCatX4 1 ⊗ₘ binaryCatX4 1) ⊗ₘ binaryCatX4 1) = (binaryCatY4 1 ⊗ₘ binaryCatY4 1) ⊗ₘ binaryCatY4 1
    rwa [hR_C, hZ_C] at hΦ1

/-- 2-copy unassisted exact conversion `ExactConvertible (expTensorPow binaryCatX4 2) (expTensorPow binaryCatY4 2)`. -/
theorem exactConvertible_expTensorPow_binaryCatX4_two :
    ExactConvertible (expTensorPow binaryCatX4 2) (expTensorPow binaryCatY4 2) := by
  have hX1 : ExactConvertible (expTensorPow binaryCatX4 1) binaryCatX4 :=
    ⟨equivCPTP (tensorLeftOneEquiv 4), fun i => matTensor_left_one_equiv (binaryCatX4 i)⟩
  have hY1 : ExactConvertible binaryCatY4 (expTensorPow binaryCatY4 1) :=
    ⟨equivCPTP (tensorLeftOneEquiv 4).symm, fun i => matTensor_left_one_symm_equiv (binaryCatY4 i)⟩
  have hX2 : ExactConvertible (expTensorPow binaryCatX4 2) (binaryCatX4 ⊗ₑ binaryCatX4) :=
    hX1.tensor (ExactConvertible.refl binaryCatX4)
  have hY2 : ExactConvertible (binaryCatY4 ⊗ₑ binaryCatY4) (expTensorPow binaryCatY4 2) :=
    hY1.tensor (ExactConvertible.refl binaryCatY4)
  exact (hX2.trans exactConvertible_binaryCatX4_pair).trans hY2

/-- 3-copy unassisted exact conversion `ExactConvertible (expTensorPow binaryCatX4 3) (expTensorPow binaryCatY4 3)`. -/
theorem exactConvertible_expTensorPow_binaryCatX4_three :
    ExactConvertible (expTensorPow binaryCatX4 3) (expTensorPow binaryCatY4 3) := by
  have hX1 : ExactConvertible (expTensorPow binaryCatX4 1) binaryCatX4 :=
    ⟨equivCPTP (tensorLeftOneEquiv 4), fun i => matTensor_left_one_equiv (binaryCatX4 i)⟩
  have hY1 : ExactConvertible binaryCatY4 (expTensorPow binaryCatY4 1) :=
    ⟨equivCPTP (tensorLeftOneEquiv 4).symm, fun i => matTensor_left_one_symm_equiv (binaryCatY4 i)⟩
  have hX3 : ExactConvertible (expTensorPow binaryCatX4 3) ((binaryCatX4 ⊗ₑ binaryCatX4) ⊗ₑ binaryCatX4) :=
    (hX1.tensor (ExactConvertible.refl binaryCatX4)).tensor (ExactConvertible.refl binaryCatX4)
  have hY3 : ExactConvertible ((binaryCatY4 ⊗ₑ binaryCatY4) ⊗ₑ binaryCatY4) (expTensorPow binaryCatY4 3) :=
    (hY1.tensor (ExactConvertible.refl binaryCatY4)).tensor (ExactConvertible.refl binaryCatY4)
  exact (hX3.trans exactConvertible_binaryCatX4_triple).trans hY3

/-- **Multi-Copy Unassisted Self-Healing Theorem (`qubit activation §5`)**:
    For **every** block length `n ≥ 2`, `expTensorPow binaryCatX4 n` converts directly to
    `expTensorPow binaryCatY4 n` via an explicit physical `CPTPMap` with NO catalyst required! -/
theorem exactConvertible_expTensorPow_binaryCatX4_of_two_le :
    ∀ n : ℕ, 2 ≤ n → ExactConvertible (expTensorPow binaryCatX4 n) (expTensorPow binaryCatY4 n)
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => exactConvertible_expTensorPow_binaryCatX4_two
  | 3, _ => exactConvertible_expTensorPow_binaryCatX4_three
  | m + 4, _ => by
      have ih := exactConvertible_expTensorPow_binaryCatX4_of_two_le (m + 2) (by omega)
      have hsum : m + 4 = (m + 2) + 2 := by omega
      rw [hsum]
      exact ih.expTensorPow_add exactConvertible_expTensorPow_binaryCatX4_two

/-- **Pillar I Master Theorem (`qubit activation`)**:
    Complete package of strict non-commuting qubit catalytic advantage over all finite-dimensional
    classical (commuting) catalysts, single-copy qubit catalyst preparation, and multi-copy
    unassisted self-healing (`n ≥ 2`). -/
theorem binaryCat_pure_quantum_catalysis_master :
    IsFaithfulExperiment binaryCatX4 ∧
    IsFaithfulExperiment binaryCatY4 ∧
    IsIrreducibleExperiment binaryCatX4 ∧
    IsIrreducibleExperiment binaryCatY4 ∧
    (∀ (d_c : ℕ) (K : Experiment 2 d_c),
      IsPairwiseNonOrthogonal K → K 0 * K 1 = K 1 * K 0 →
      ¬ CatalyticConvertibleWith binaryCatX4 binaryCatY4 K) ∧
    ¬ ExactConvertible binaryCatX4 binaryCatY4 ∧
    (IsFaithfulExperiment binaryCatKubit ∧
      binaryCatKubit 0 * binaryCatKubit 1 ≠ binaryCatKubit 1 * binaryCatKubit 0 ∧
      CatalyticConvertibleWith binaryCatX4 binaryCatY4 binaryCatKubit ∧
      ExactConvertible binaryCatX4 binaryCatKubit) ∧
    (∀ n : ℕ, 2 ≤ n → ExactConvertible (expTensorPow binaryCatX4 n) (expTensorPow binaryCatY4 n)) :=
  ⟨isFaithful_binaryCatX4,
   isFaithful_binaryCatY4,
   isIrreducible_binaryCatX4,
   isIrreducible_binaryCatY4,
   fun _ K hK hc => no_commuting_catalyst_binaryCatX4_binaryCatY4 K hK hc,
   not_exactConvertible_binaryCatX4_binaryCatY4,
   ⟨isFaithful_binaryCatKubit,
    binaryCatKubit_noncommuting,
    catalyticConvertibleWith_binaryCatX4_binaryCatY4_binaryCatKubit,
    exactConvertible_binaryCatX4_binaryCatKubit⟩,
   exactConvertible_expTensorPow_binaryCatX4_of_two_le⟩

end QuantumCat
