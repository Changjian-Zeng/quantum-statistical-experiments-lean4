module

public import QuantumCat.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-!
# Spectral Intertwining Rigidity, Catalyst Compression & Zero-Spectrum Explicit Kraus Engine
(`QuantumCat/IntertwiningChoi.lean`)

This module provides the shared structural engine underlying both pillars of `QuantumCat`:
1. **Structural `CPTPMap` Combinators**: Index-equivalence relabeling (`equivCPTP`), trace-discarding
   channels (`discardCPTP`), complete diagonal dephasing (`dephaseCPTP`), and column-stochastic
   classical Markov kernels (`classicalKernelCPTP`), plus `expTensorPow` additivity equivalences;
2. **Strict Diagonal Dominance, Spectral Square Roots & Geometric Mean Operator**:
   Elementary sum-of-squares proof of `IsPD` for strictly diagonally dominant real symmetric
   matrices (`isPD_of_strict_diag_dominant_real`), positive definite matrix square roots / inverses
   (`matSqrtPD`, `matInvSqrtPD`, `matInvPD`), the Kubo-Ando geometric-mean intertwining operator
   (`exists_geomMean_intertwiner`: `M ρ₁ M = ρ₀`, commuting with `ρ₁` whenever `ρ₀ ρ₁ = ρ₁ ρ₀`),
   and the universal two-state irreducibility criterion (`isIrreducible_of_simple_diag_and_connected`);
3. **Five-Step Root-Fidelity Trace Identity & Kraus Spectral Intertwining Rigidity**:
   Pure trace-algebra proof that `(Tr(ρ₁ M_E)).re ≤ (Tr(σ₁ M_T)).re` under every `CPTPMap` sending
   `(M_E ρ₁ M_E, ρ₁) ↦ (M_T σ₁ M_T, σ₁)`, and that equality with `IsPD ρ₁` rigidly forces
   `M_T * Φ.K k = Φ.K k * M_E` for every Kraus operator `Φ.K k`;
4. **Two-Step Non-Orthogonal Catalyst Support Compression (`support compression`)**:
   Compresses any pairwise non-orthogonal catalyst `K` (`IsPairwiseNonOrthogonal K`) on a faithful
   input `X` into a faithful same-support catalyst `L` of dimension `0 < d'_c ≤ d_c`, preserving
   commutativity (`K 0 * K 1 = K 1 * K 0 → L 0 * L 1 = L 1 * L 0`);
5. **Zero-Spectral-Theorem Explicit 1-Term + 2-Term Kraus Intertwining Engine**:
   Directly constructs an explicit finite-Kraus `CPTPMap D D` from defect-graded off-diagonal supply
   pairs via diagonal weight borrowing, proving `∑ K_rᴴ K_r = 1`, `Φ(R) = Z`, and
   `Φ(M R M) = M Z M` by elementary basis orthogonality without Choi inversion or spectral decomposition.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCat

open Matrix BigOperators Unitary
open scoped ComplexConjugate

/-! ## 1. Standard Matrix Units and Structural `CPTPMap` Combinators -/

/-- Elementary matrix unit `E_{a, b} = |a⟩⟨b|` on `Fin r × Fin c`. -/
def matUnit {r c : ℕ} (a : Fin r) (b : Fin c) : Matrix (Fin r) (Fin c) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

@[simp]
lemma matUnit_apply {r c : ℕ} (a i : Fin r) (b j : Fin c) :
    matUnit a b i j = if i = a ∧ j = b then 1 else 0 := rfl

lemma matUnit_conjTranspose {r c : ℕ} (a : Fin r) (b : Fin c) :
    (matUnit a b)ᴴ = matUnit b a := by
  ext i j
  simp only [conjTranspose_apply, matUnit_apply]
  by_cases h : j = a ∧ i = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

lemma matUnit_mul_matUnit {m n p : ℕ} (a : Fin m) (b₁ b₂ : Fin n) (c : Fin p) :
    matUnit a b₁ * matUnit b₂ c = if b₁ = b₂ then matUnit a c else 0 := by
  ext i k
  simp only [Matrix.mul_apply, matUnit_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.sum_eq_single b₁]
    · by_cases hi : i = a <;> by_cases hk : k = c <;> simp [hi, hk]
    · intro x _ hx; simp [hx]
    · intro h; exact False.elim (h (Finset.mem_univ b₁))
  · simp only [hb, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = b₁
    · subst hx; simp [hb]
    · simp [hx]

lemma matUnit_sandwich {m n : ℕ} (a₁ a₂ : Fin m) (b₁ b₂ : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    matUnit a₁ b₁ * R * matUnit b₂ a₂ = R b₁ b₂ • matUnit a₁ a₂ := by
  ext i k
  simp only [Matrix.mul_apply, matUnit_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b₂]
  · rw [Finset.sum_eq_single b₁]
    · by_cases hi : i = a₁ <;> by_cases hk : k = a₂ <;> simp [hi, hk]
    · intro x _ hx; simp [hx]
    · intro h; exact False.elim (h (Finset.mem_univ b₁))
  · intro y _ hy
    have hz : y = b₂ ∧ k = a₂ ↔ False := ⟨fun h => hy h.1, False.elim⟩
    simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ b₂))

lemma sum_matUnit_diag (d : ℕ) :
    (∑ i : Fin d, matUnit i i) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext r c
  simp only [Matrix.sum_apply, matUnit_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hrx : r = x
    · subst hrx; simp [Ne.symm hrc]
    · simp [hrx]

lemma trace_mul_matUnit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    Matrix.trace (A * matUnit a b) = A b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matUnit_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  · intro y _ hy
    exact Finset.sum_eq_zero fun x _ => by simp [hy]
  · intro h; exact False.elim (h (Finset.mem_univ b))

/-- Unitary index-relabeling CPTP channel induced by an equivalence `e : Fin d₁ ≃ Fin d₂`. -/
def equivCPTP {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : CPTPMap d₁ d₂ where
  r := 1
  K := fun _ => Matrix.of fun i j => if e j = i then 1 else 0
  trace_preserving := by
    rw [Fin.sum_univ_one]
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : e b ≠ e a := fun h => hab (e.injective h.symm)
        simp [hab, hne]
    · intro y _ hy
      have h1 : ¬(e a = y) := Ne.symm hy
      simp [h1]
    · intro h; exact False.elim (h (Finset.mem_univ (e a)))

lemma equivCPTP_apply {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (equivCPTP e).apply ρ = Matrix.of (fun i j => ρ (e.symm i) (e.symm j)) := by
  unfold CPTPMap.apply equivCPTP
  dsimp only
  rw [Fin.sum_univ_one]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : e x ≠ i := fun h => hx ((e.symm_apply_eq).mpr h.symm).symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro y _ hy
    have hne : e y ≠ j := fun h => hy ((e.symm_apply_eq).mpr h.symm).symm
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Trace-discarding CPTP channel `ρ ↦ (Tr ρ) • I₁` from dimension `d` to dimension `1`. -/
def discardCPTP (d : ℕ) : CPTPMap d 1 where
  r := d
  K := fun i => matUnit 0 i
  trace_preserving := by
    have h : ∀ i : Fin d, (matUnit (0 : Fin 1) i)ᴴ * matUnit 0 i = matUnit i i := by
      intro i
      rw [matUnit_conjTranspose, matUnit_mul_matUnit]
      simp
    simp_rw [h, sum_matUnit_diag]

lemma discardCPTP_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (discardCPTP d).apply ρ = Matrix.trace ρ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  unfold CPTPMap.apply discardCPTP
  dsimp only
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.sum_apply, matUnit_conjTranspose, matUnit_sandwich, Matrix.trace, Matrix.diag]

/-- Complete diagonal dephasing CPTP channel `ρ ↦ diag(ρ₀₀, ..., ρ_{d-1, d-1})`. -/
def dephaseCPTP (d : ℕ) : CPTPMap d d where
  r := d
  K := fun i => matUnit i i
  trace_preserving := by
    have h : ∀ i : Fin d, (matUnit i i)ᴴ * matUnit i i = matUnit i i := by
      intro i; rw [matUnit_conjTranspose, matUnit_mul_matUnit]; simp
    simp_rw [h, sum_matUnit_diag]

lemma dephaseCPTP_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (dephaseCPTP d).apply ρ = diagonal (fun i => ρ i i) := by
  unfold CPTPMap.apply dephaseCPTP
  dsimp only
  ext a b
  simp only [Matrix.sum_apply, matUnit_conjTranspose, matUnit_sandwich,
    Matrix.smul_apply, matUnit_apply, smul_eq_mul, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hax : a = x
    · subst hax; simp [Ne.symm hab]
    · simp [hax]

/-- Classical column-stochastic Markov kernel lifted to a physical CPTP channel
    with Kraus operators `K_{i, j} = √(W i j) |i⟩⟨j|`. -/
def classicalKernelCPTP {d₁ d₂ : ℕ} (W : Fin d₂ → Fin d₁ → ℝ)
    (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i : Fin d₂, W i j = 1) :
    CPTPMap d₁ d₂ where
  r := d₂ * d₁
  K := fun p =>
    let ij := finProdFinEquiv.symm p
    (Real.sqrt (W ij.1 ij.2) : ℂ) • matUnit ij.1 ij.2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hterm : ∀ (i : Fin d₂) (j : Fin d₁),
        ((Real.sqrt (W i j) : ℂ) • matUnit i j)ᴴ * ((Real.sqrt (W i j) : ℂ) • matUnit i j) =
        (W i j : ℂ) • matUnit j j := by
      intro i j
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        matUnit_conjTranspose, matUnit_mul_matUnit]
      simp only [↓reduceIte]
      congr 1
      norm_cast
      exact Real.mul_self_sqrt (hnn i j)
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hcolC : ∀ j : Fin d₁,
        (∑ i : Fin d₂, (W i j : ℂ) • matUnit j j) = matUnit j j := by
      intro j
      rw [← Finset.sum_smul]
      have hs : (∑ i : Fin d₂, (W i j : ℂ)) = 1 := by
        norm_cast
        exact hcol j
      rw [hs, one_smul]
    simp_rw [hcolC, sum_matUnit_diag]

lemma classicalKernelCPTP_apply_diagonal {d₁ d₂ : ℕ} (W : Fin d₂ → Fin d₁ → ℝ)
    (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i : Fin d₂, W i j = 1)
    (p : Fin d₁ → ℝ) :
    (classicalKernelCPTP W hnn hcol).apply (diagonal (fun j => (p j : ℂ))) =
      diagonal (fun i => ((∑ j : Fin d₁, W i j * p j : ℝ) : ℂ)) := by
  unfold CPTPMap.apply classicalKernelCPTP
  dsimp only
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hterm : ∀ (i : Fin d₂) (j : Fin d₁),
      ((Real.sqrt (W i j) : ℂ) • matUnit i j) * diagonal (fun k => (p k : ℂ)) *
        ((Real.sqrt (W i j) : ℂ) • matUnit i j)ᴴ =
      ((W i j * p j : ℝ) : ℂ) • matUnit i i := by
    intro i j
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, matUnit_conjTranspose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      matUnit_sandwich, diagonal_apply_eq, smul_smul]
    congr 1
    have hsq : Real.sqrt (W i j) * Real.sqrt (W i j) = W i j := Real.mul_self_sqrt (hnn i j)
    push_cast
    calc
      (Real.sqrt (W i j) : ℂ) * (Real.sqrt (W i j) : ℂ) * (p j : ℂ)
          = ((Real.sqrt (W i j) * Real.sqrt (W i j) : ℝ) : ℂ) * (p j : ℂ) := by push_cast; ring
      _ = (W i j : ℂ) * (p j : ℂ) := by rw [hsq]
  simp_rw [hterm]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit_apply, smul_eq_mul, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp [Complex.ofReal_sum]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hai : a = i
    · subst hai; simp [Ne.symm hab]
    · simp [hai]

/-! ### Tensor Product Associativity, Unit Elimination, and `expTensorPow` Additivity -/

/-- Associativity equivalence `Fin (d₁ * d₂ * d₃) ≃ Fin (d₁ * (d₂ * d₃))`. -/
def tensorAssocEquiv (d₁ d₂ d₃ : ℕ) : Fin (d₁ * d₂ * d₃) ≃ Fin (d₁ * (d₂ * d₃)) :=
  finProdFinEquiv.symm.trans
    (((Equiv.prodCongrLeft fun _ => finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _)).trans
      ((Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv))

lemma matTensor_assoc_equiv {d₁ d₂ d₃ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (C : Matrix (Fin d₃) (Fin d₃) ℂ) :
    (equivCPTP (tensorAssocEquiv d₁ d₂ d₃)).apply ((A ⊗ₘ B) ⊗ₘ C) = A ⊗ₘ (B ⊗ₘ C) := by
  rw [equivCPTP_apply]
  ext p q
  obtain ⟨⟨i₁, y⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j₁, z⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨i₂, i₃⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨j₂, j₃⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [tensorAssocEquiv, matTensor_apply, Matrix.of_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  dsimp [Equiv.prodCongrLeft, Equiv.prodCongrRight, Equiv.prodAssoc]
  simp only [Equiv.symm_apply_apply, mul_assoc]

lemma matTensor_assoc_symm_equiv {d₁ d₂ d₃ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (C : Matrix (Fin d₃) (Fin d₃) ℂ) :
    (equivCPTP (tensorAssocEquiv d₁ d₂ d₃).symm).apply (A ⊗ₘ (B ⊗ₘ C)) = (A ⊗ₘ B) ⊗ₘ C := by
  rw [equivCPTP_apply]
  ext p q
  obtain ⟨⟨x, i₃⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨w, j₃⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective w
  simp only [tensorAssocEquiv, matTensor_apply, Matrix.of_apply, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  dsimp [Equiv.prodCongrLeft, Equiv.prodCongrRight, Equiv.prodAssoc]
  simp only [Equiv.symm_apply_apply, mul_assoc]

/-- Commutativity equivalence `Fin (d₁ * d₂) ≃ Fin (d₂ * d₁)` for tensor swap. -/
def tensorCommEquiv (d₁ d₂ : ℕ) : Fin (d₁ * d₂) ≃ Fin (d₂ * d₁) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

lemma matTensor_comm_equiv {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (equivCPTP (tensorCommEquiv d₁ d₂)).apply (A ⊗ₘ B) = B ⊗ₘ A := by
  rw [equivCPTP_apply]
  ext p q
  obtain ⟨⟨i₂, i₁⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j₂, j₁⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [tensorCommEquiv, matTensor_apply, Matrix.of_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  dsimp [Equiv.prodComm]
  simp only [mul_comm]

/-- Right-unit equivalence `Fin (d * 1) ≃ Fin d`. -/
def tensorRightOneEquiv (d : ℕ) : Fin (d * 1) ≃ Fin d where
  toFun p := (finProdFinEquiv.symm p).1
  invFun i := finProdFinEquiv (i, 0)
  left_inv p := by
    obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective p
    fin_cases u
    simp
  right_inv i := by simp

lemma matTensor_right_one_equiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (equivCPTP (tensorRightOneEquiv d)).apply (A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = A := by
  rw [equivCPTP_apply]
  ext i j
  change (A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (finProdFinEquiv (i, 0)) (finProdFinEquiv (j, 0)) = A i j
  rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

lemma matTensor_right_one_symm_equiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (equivCPTP (tensorRightOneEquiv d).symm).apply A = A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [equivCPTP_apply]
  ext p q
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective q
  fin_cases u; fin_cases v
  change A (finProdFinEquiv.symm (finProdFinEquiv (i, 0))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, 0))).1 =
    (A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (finProdFinEquiv (i, 0)) (finProdFinEquiv (j, 0))
  rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

/-- Left-unit equivalence `Fin (1 * d) ≃ Fin d`. -/
def tensorLeftOneEquiv (d : ℕ) : Fin (1 * d) ≃ Fin d where
  toFun p := (finProdFinEquiv.symm p).2
  invFun i := finProdFinEquiv (0, i)
  left_inv p := by
    obtain ⟨⟨u, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    fin_cases u
    simp
  right_inv i := by simp

lemma matTensor_left_one_equiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (equivCPTP (tensorLeftOneEquiv d)).apply ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ A) = A := by
  rw [equivCPTP_apply]
  ext i j
  change ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ A) (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)) = A i j
  rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

lemma matTensor_left_one_symm_equiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (equivCPTP (tensorLeftOneEquiv d).symm).apply A = (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ A := by
  rw [equivCPTP_apply]
  ext p q
  obtain ⟨⟨u, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  fin_cases u; fin_cases v
  change A (finProdFinEquiv.symm (finProdFinEquiv (0, a))).2
      (finProdFinEquiv.symm (finProdFinEquiv (0, b))).2 =
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ A) (finProdFinEquiv (0, a)) (finProdFinEquiv (0, b))
  rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

lemma exactConvertible_expTensorPow_one_iff {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) :
    ExactConvertible (expTensorPow X 1) (expTensorPow Y 1) ↔ ExactConvertible X Y := by
  have hX1 : ExactConvertible X (expTensorPow X 1) :=
    ⟨equivCPTP (tensorLeftOneEquiv d₁).symm, fun i => matTensor_left_one_symm_equiv (X i)⟩
  have hX2 : ExactConvertible (expTensorPow X 1) X :=
    ⟨equivCPTP (tensorLeftOneEquiv d₁), fun i => matTensor_left_one_equiv (X i)⟩
  have hY1 : ExactConvertible Y (expTensorPow Y 1) :=
    ⟨equivCPTP (tensorLeftOneEquiv d₂).symm, fun i => matTensor_left_one_symm_equiv (Y i)⟩
  have hY2 : ExactConvertible (expTensorPow Y 1) Y :=
    ⟨equivCPTP (tensorLeftOneEquiv d₂), fun i => matTensor_left_one_equiv (Y i)⟩
  exact ⟨fun h => (hX1.trans h).trans hY2, fun h => (hX2.trans h).trans hY1⟩

lemma expTensorPow_add_exactConvertible {h d : ℕ} (X : Experiment h d) (a : ℕ) :
    ∀ b : ℕ,
      ExactConvertible (expTensorPow X (a + b)) (expTensorPow X a ⊗ₑ expTensorPow X b) ∧
      ExactConvertible (expTensorPow X a ⊗ₑ expTensorPow X b) (expTensorPow X (a + b))
  | 0 =>
    ⟨⟨equivCPTP (tensorRightOneEquiv (d ^ a)).symm,
      fun i => matTensor_right_one_symm_equiv (matTensorPow (X i) a)⟩,
     ⟨equivCPTP (tensorRightOneEquiv (d ^ a)),
      fun i => matTensor_right_one_equiv (matTensorPow (X i) a)⟩⟩
  | b + 1 => by
    obtain ⟨ih1, ih2⟩ := expTensorPow_add_exactConvertible X a b
    have hassoc1 : ExactConvertible
        ((expTensorPow X a ⊗ₑ expTensorPow X b) ⊗ₑ X)
        (expTensorPow X a ⊗ₑ (expTensorPow X b ⊗ₑ X)) :=
      ⟨equivCPTP (tensorAssocEquiv (d ^ a) (d ^ b) d),
        fun i => matTensor_assoc_equiv (matTensorPow (X i) a) (matTensorPow (X i) b) (X i)⟩
    have hassoc2 : ExactConvertible
        (expTensorPow X a ⊗ₑ (expTensorPow X b ⊗ₑ X))
        ((expTensorPow X a ⊗ₑ expTensorPow X b) ⊗ₑ X) :=
      ⟨equivCPTP (tensorAssocEquiv (d ^ a) (d ^ b) d).symm,
        fun i => matTensor_assoc_symm_equiv (matTensorPow (X i) a) (matTensorPow (X i) b) (X i)⟩
    exact ⟨(ih1.tensor (ExactConvertible.refl X)).trans hassoc1,
           hassoc2.trans (ih2.tensor (ExactConvertible.refl X))⟩

lemma ExactConvertible.expTensorPow_add {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} {a b m₁ m₂ : ℕ}
    (ha : ExactConvertible (expTensorPow X a) (expTensorPow Y m₁))
    (hb : ExactConvertible (expTensorPow X b) (expTensorPow Y m₂)) :
    ExactConvertible (expTensorPow X (a + b)) (expTensorPow Y (m₁ + m₂)) :=
  ((expTensorPow_add_exactConvertible X a b).1.trans (ha.tensor hb)).trans
    (expTensorPow_add_exactConvertible Y m₁ m₂).2

/-! ## 2. Strict Diagonal Dominance, Spectral Square Roots, Geometric Mean & Irreducibility -/

/-- Strict diagonal dominance implies `IsPD` for real symmetric matrices lifted to `ℂ`. -/
lemma isPD_of_strict_diag_dominant_real {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hsym : ∀ i j : Fin d, B i j = B j i)
    (hdom : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| < B i i) :
    IsPD (B.map Complex.ofReal) := by
  have hHerm : (B.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (hsym j i)
  refine ⟨hHerm, fun v hv => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hre : (vecQuad (B.map Complex.ofReal) v).re =
      ∑ i : Fin d, ∑ j : Fin d, B i j * ((star (v i)) * v j).re := by
    simp only [vecQuad, mulVec, dotProduct, Matrix.map_apply, Pi.star_apply,
      Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : star (v i) * ((B i j : ℂ) * v j) = (B i j : ℂ) * (star (v i) * v j) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hpair : ∀ i j : Fin d,
      -|B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2 ≤
        B i j * ((star (v i)) * v j).re := by
    intro i j
    have hcs : 2 * |B i j * ((star (v i)) * v j).re| ≤
        |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) := by
      rw [abs_mul]
      have hprod : 2 * |((star (v i)) * v j).re| ≤
          Complex.normSq (v i) + Complex.normSq (v j) := by
        simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        rcases abs_cases ((v i).re * (v j).re - -(v i).im * (v j).im) with ⟨_, _⟩ | ⟨_, _⟩
        · nlinarith [sq_nonneg ((v i).re - (v j).re), sq_nonneg ((v i).im - (v j).im)]
        · nlinarith [sq_nonneg ((v i).re + (v j).re), sq_nonneg ((v i).im + (v j).im)]
      nlinarith [abs_nonneg (B i j)]
    linarith [neg_abs_le (B i j * ((star (v i)) * v j).re)]
  have hrow : ∀ i : Fin d,
      B i i * Complex.normSq (v i) -
        ∑ j ∈ Finset.univ.erase i, |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2 ≤
      ∑ j : Fin d, B i j * ((star (v i)) * v j).re := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : B i i * ((star (v i)) * v i).re = B i i * Complex.normSq (v i) := by
      rw [RCLike.star_def, mul_comm (starRingEnd ℂ (v i)), Complex.mul_conj, Complex.ofReal_re]
    rw [hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hsum_neg :
        ∑ j ∈ Finset.univ.erase i, -(|B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) ≤
        ∑ j ∈ Finset.univ.erase i, B i j * ((star (v i)) * v j).re :=
      Finset.sum_le_sum fun j _ => by linarith [hpair i j]
    linarith
  have hsum_le :
      (∑ i : Fin d, (B i i - ∑ j ∈ Finset.univ.erase i, |B i j|) * Complex.normSq (v i)) ≤
      ∑ i : Fin d, ∑ j : Fin d, B i j * ((star (v i)) * v j).re := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => hrow i)
    have hsym_abs : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| * Complex.normSq (v j)) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| * Complex.normSq (v i) := by
      have hfull : ∀ f : Fin d → ℝ,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| * f j) =
          ∑ i : Fin d, ∑ j : Fin d, (if j = i then 0 else |B i j| * f j) := by
        intro f; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j => if j = i then 0 else |B i j| * f j)
          (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hfull, Finset.sum_comm]
      have hfull2 : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| * Complex.normSq (v i)) =
          ∑ j : Fin d, ∑ i : Fin d, (if i = j then 0 else |B j i| * Complex.normSq (v j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.add_sum_erase Finset.univ
          (fun i => if i = j then 0 else |B j i| * Complex.normSq (v j)) (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hfull2]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hsym i j]
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := Ne.symm hij
        simp [hij, hji]
    have halg :
        (∑ i : Fin d, (B i i * Complex.normSq (v i) -
          ∑ j ∈ Finset.univ.erase i,
            |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2)) =
        ∑ i : Fin d, (B i i - ∑ j ∈ Finset.univ.erase i, |B i j|) * Complex.normSq (v i) := by
      simp_rw [Finset.sum_sub_distrib]
      have hsplit : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| * Complex.normSq (v i)) / 2 +
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |B i j| * Complex.normSq (v j)) / 2 := by
        rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hsym_abs, add_halves, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_mul, Finset.sum_mul]
    linarith
  have hpos_lhs :
      0 < ∑ i : Fin d, (B i i - ∑ j ∈ Finset.univ.erase i, |B i j|) * Complex.normSq (v i) := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hdom i))) (Complex.normSq_nonneg (v i))
    · exact mul_pos (sub_pos.mpr (hdom i₀)) (Complex.normSq_pos.mpr hi₀)
  exact lt_of_lt_of_le hpos_lhs hsum_le

/-- Congruence by an invertible Hermitian matrix preserves `IsPD`. -/
lemma IsPD.conj_invertible {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : IsPD B)
    {S S_inv : Matrix (Fin d) (Fin d) ℂ} (hSH : S.IsHermitian)
    (hinv : S_inv * S = 1) :
    IsPD (S * B * S) := by
  have h1 : S * B * S = S * B * Sᴴ := by rw [hSH.eq]
  rw [h1]
  refine ⟨(hB.isPSD.conj S).1, fun v hv => ?_⟩
  rw [vecQuad_conj, hSH.eq]
  apply hB.2 (S *ᵥ v)
  intro hzero
  apply hv
  calc
    v = (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v := (one_mulVec v).symm
    _ = (S_inv * S) *ᵥ v := by rw [hinv]
    _ = S_inv *ᵥ (S *ᵥ v) := (mulVec_mulVec v S_inv S).symm
    _ = 0 := by rw [hzero, mulVec_zero]

/-- Congruence by a positive real diagonal matrix preserves `IsPD`. -/
lemma isPD_conj_pos_diag {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : IsPD B)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) :
    IsPD (diagonal (fun i => (m i : ℂ)) * B * diagonal (fun i => (m i : ℂ))) := by
  refine hB.conj_invertible (S_inv := diagonal (fun i => ((m i)⁻¹ : ℂ))) ?_ ?_
  · ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  · rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hne : (m i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hm i))
      simp [inv_mul_cancel₀ hne]
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-! ### Eigenvalues, Spectral Square Roots, and Kubo-Ando Geometric Mean Operator -/

lemma eigenvalues_nonneg_of_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (i : Fin d) :
    0 ≤ hA.1.eigenvalues i := by
  rw [hA.1.eigenvalues_eq i]
  exact hA.2 _

lemma eigenvalues_pos_of_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (i : Fin d) :
    0 < hA.1.eigenvalues i := by
  rw [hA.1.eigenvalues_eq i]
  apply hA.2
  intro hzero
  have h1 := hA.1.star_eigenvectorUnitary_mulVec i
  rw [hzero, mulVec_zero] at h1
  have h2 := congrFun h1 i
  simp at h2

lemma isHermitian_diagonal_real {d : ℕ} (f : Fin d → ℝ) :
    (diagonal (fun i => (f i : ℂ))).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

lemma isPSD_diagonal_real {d : ℕ} {f : Fin d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    IsPSD (diagonal (fun i => (f i : ℂ))) := by
  refine ⟨isHermitian_diagonal_real f, fun v => ?_⟩
  have hq : (vecQuad (diagonal (fun i => (f i : ℂ))) v).re =
      ∑ i : Fin d, f i * Complex.normSq (v i) := by
    simp only [vecQuad, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : starRingEnd ℂ (v i) * ((f i : ℂ) * v i) =
        (f i : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
    rw [hm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (Complex.normSq_nonneg (v i))

lemma isPD_diagonal_real {d : ℕ} {f : Fin d → ℝ} (hf : ∀ i, 0 < f i) :
    IsPD (diagonal (fun i => (f i : ℂ))) := by
  refine ⟨isHermitian_diagonal_real f, fun v hv => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hq : (vecQuad (diagonal (fun i => (f i : ℂ))) v).re =
      ∑ i : Fin d, f i * Complex.normSq (v i) := by
    simp only [vecQuad, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : starRingEnd ℂ (v i) * ((f i : ℂ) * v i) =
        (f i : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
    rw [hm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hq]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hf i)) (Complex.normSq_nonneg (v i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) (Complex.normSq_pos.mpr hi₀)⟩

/-- Spectral functional calculus `U * diag(f(λ_i)) * Uᴴ` on a Hermitian matrix `A`. -/
def hermFuncCalc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ

lemma hermFuncCalc_congr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : Fin d, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hermFuncCalc hA f = hermFuncCalc hA g := by
  unfold hermFuncCalc
  dsimp only
  have hd : (fun i : Fin d => (f (hA.eigenvalues i) : ℂ)) =
      (fun i : Fin d => (g (hA.eigenvalues i) : ℂ)) := by
    ext i; exact congrArg Complex.ofReal (hfg i)
  rw [hd]

lemma hermFuncCalc_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFuncCalc hA id = A := by
  have hspec := hA.spectral_theorem
  rw [conjStarAlgAut_apply] at hspec
  exact hspec.symm

lemma hermFuncCalc_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (hermFuncCalc hA f).IsHermitian := by
  unfold hermFuncCalc
  dsimp only
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_diagonal_real (fun i => f (hA.eigenvalues i))).eq, Matrix.mul_assoc]

lemma hermFuncCalc_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    hermFuncCalc hA f * hermFuncCalc hA g = hermFuncCalc hA (fun x => f x * g x) := by
  unfold hermFuncCalc
  dsimp only
  have hUU : (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ)
      = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
          (((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
            (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
          diagonal (fun i => (g (hA.eigenvalues i) : ℂ)))) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by
      rw [hUU, Matrix.one_mul, diagonal_mul_diagonal]
      have hd : (fun i : Fin d => (f (hA.eigenvalues i) : ℂ) * (g (hA.eigenvalues i) : ℂ)) =
          (fun i : Fin d => ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) := by
        ext i; simp
      rw [hd]

lemma hermFuncCalc_const_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFuncCalc hA (fun _ => 1) = 1 := by
  unfold hermFuncCalc
  dsimp only
  have h1 : diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma hermFuncCalc_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    IsPSD (hermFuncCalc hA f) := by
  unfold hermFuncCalc
  exact (isPSD_diagonal_real hf).conj _

lemma hermFuncCalc_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i, 0 < f (hA.eigenvalues i)) :
    IsPD (hermFuncCalc hA f) := by
  unfold hermFuncCalc
  dsimp only
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  refine ⟨hermFuncCalc_isHermitian hA f, fun v hv => ?_⟩
  rw [vecQuad_conj]
  apply (isPD_diagonal_real hf).2 (Uᴴ *ᵥ v)
  intro hz
  apply hv
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  calc
    v = (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v := (one_mulVec v).symm
    _ = (U * Uᴴ) *ᵥ v := by rw [hUU]
    _ = U *ᵥ (Uᴴ *ᵥ v) := (mulVec_mulVec v U Uᴴ).symm
    _ = 0 := by rw [hz, mulVec_zero]

/-- Commutativity transfer: any matrix `B` commuting with Hermitian `A` commutes with
    every functional calculus `hermFuncCalc hA f`! -/
lemma commute_hermFuncCalc_of_commute {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hcomm : A * B = B * A) (f : ℝ → ℝ) :
    hermFuncCalc hA f * B = B * hermFuncCalc hA f := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hA_eq : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ :=
    (hermFuncCalc_id hA).symm
  let B' := Uᴴ * B * U
  have hdiag_comm :
      diagonal (fun i => (hA.eigenvalues i : ℂ)) * B' =
      B' * diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have hc : Uᴴ * (A * B) * U = Uᴴ * (B * A) * U := by rw [hcomm]
    rw [hA_eq] at hc
    have hL : Uᴴ * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ * B) * U =
        diagonal (fun i => (hA.eigenvalues i : ℂ)) * B' := by
      dsimp [B']
      calc
        Uᴴ * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ * B) * U
            = (Uᴴ * U) * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * B * U) := by
              simp [Matrix.mul_assoc]
        _ = _ := by rw [hU_star, Matrix.one_mul]
    have hR : Uᴴ * (B * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)) * U =
        B' * diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
      dsimp [B']
      calc
        Uᴴ * (B * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)) * U
            = (Uᴴ * B * U) * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * U) := by
              simp [Matrix.mul_assoc]
        _ = _ := by rw [hU_star, Matrix.mul_one]
    rwa [hL, hR] at hc
  have hf_comm :
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * B' =
      B' * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) := by
    ext i j
    simp only [diagonal_mul, mul_diagonal]
    have hij := congrFun (congrFun hdiag_comm i) j
    simp only [diagonal_mul, mul_diagonal] at hij
    by_cases hbij : B' i j = 0
    · simp [hbij]
    · have heqC : (hA.eigenvalues i : ℂ) = (hA.eigenvalues j : ℂ) := by
        apply mul_right_cancel₀ hbij
        rw [hij, mul_comm]
      have heqR : hA.eigenvalues i = hA.eigenvalues j := Complex.ofReal_injective heqC
      rw [heqR, mul_comm]
  unfold hermFuncCalc
  dsimp only
  have hB_back : B = U * B' * Uᴴ := by
    dsimp [B']
    calc
      B = 1 * B * 1 := by simp
      _ = (U * Uᴴ) * B * (U * Uᴴ) := by rw [hU_mul]
      _ = U * (Uᴴ * B * U) * Uᴴ := by simp [Matrix.mul_assoc]
  conv_lhs => rw [hB_back]
  conv_rhs => rw [hB_back]
  have h1 : U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ * (U * B' * Uᴴ) =
      U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * B') * Uᴴ := by
    calc
      U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ * (U * B' * Uᴴ)
          = U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * ((Uᴴ * U) * B')) * Uᴴ := by
            simp [Matrix.mul_assoc]
      _ = _ := by rw [hU_star, Matrix.one_mul]
  have h2 : (U * B' * Uᴴ) * (U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ) =
      U * (B' * diagonal (fun i => (f (hA.eigenvalues i) : ℂ))) * Uᴴ := by
    calc
      (U * B' * Uᴴ) * (U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ)
          = U * (B' * ((Uᴴ * U) * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)))) * Uᴴ := by
            simp [Matrix.mul_assoc]
      _ = _ := by rw [hU_star, Matrix.one_mul]
  rw [h1, h2, hf_comm]

/-- Positive semidefinite square root `A^{1/2}`. -/
def matSqrtPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 Real.sqrt

lemma matSqrtPSD_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    IsPSD (matSqrtPSD hA) :=
  hermFuncCalc_isPSD hA.1 (fun _ => Real.sqrt_nonneg _)

lemma matSqrtPSD_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    matSqrtPSD hA * matSqrtPSD hA = A := by
  unfold matSqrtPSD
  rw [hermFuncCalc_mul,
      hermFuncCalc_congr hA.1 (g := id) (fun i => Real.mul_self_sqrt (eigenvalues_nonneg_of_isPSD hA i)),
      hermFuncCalc_id]

/-- Positive definite square root `A^{1/2}`, inverse square root `A^{-1/2}`, and inverse `A⁻¹`. -/
def matSqrtPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 Real.sqrt

def matInvSqrtPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 (fun x => (Real.sqrt x)⁻¹)

def matInvPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 Inv.inv

lemma matSqrtPD_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    IsPD (matSqrtPD hA) :=
  hermFuncCalc_isPD hA.1 (fun i => Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i))

lemma matInvSqrtPD_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    IsPD (matInvSqrtPD hA) :=
  hermFuncCalc_isPD hA.1 (fun i => inv_pos.mpr (Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i)))

lemma matInvPD_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    IsPD (matInvPD hA) :=
  hermFuncCalc_isPD hA.1 (fun i => inv_pos.mpr (eigenvalues_pos_of_isPD hA i))

lemma matSqrtPD_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matSqrtPD hA * matSqrtPD hA = A :=
  matSqrtPSD_sq hA.isPSD

lemma matSqrtPD_mul_invSqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matSqrtPD hA * matInvSqrtPD hA = 1 ∧ matInvSqrtPD hA * matSqrtPD hA = 1 := by
  unfold matSqrtPD matInvSqrtPD
  rw [hermFuncCalc_mul, hermFuncCalc_mul]
  have h1 : hermFuncCalc hA.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) =
      hermFuncCalc hA.1 (fun _ => 1) :=
    hermFuncCalc_congr hA.1 fun i =>
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i)))
  have h2 : hermFuncCalc hA.1 (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) =
      hermFuncCalc hA.1 (fun _ => 1) :=
    hermFuncCalc_congr hA.1 fun i =>
      inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i)))
  rw [h1, h2, hermFuncCalc_const_one]
  exact ⟨rfl, rfl⟩

lemma matInvPD_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    A * matInvPD hA = 1 ∧ matInvPD hA * A = 1 := by
  unfold matInvPD
  have hid : hermFuncCalc hA.1 id = A := hermFuncCalc_id hA.1
  have hL : A * hermFuncCalc hA.1 Inv.inv = 1 := by
    calc
      A * hermFuncCalc hA.1 Inv.inv
          = hermFuncCalc hA.1 id * hermFuncCalc hA.1 Inv.inv := by rw [hid]
      _ = hermFuncCalc hA.1 (fun _ => 1) := by
            rw [hermFuncCalc_mul]
            exact hermFuncCalc_congr hA.1 fun i =>
              mul_inv_cancel₀ (ne_of_gt (eigenvalues_pos_of_isPD hA i))
      _ = 1 := hermFuncCalc_const_one hA.1
  have hR : hermFuncCalc hA.1 Inv.inv * A = 1 := by
    calc
      hermFuncCalc hA.1 Inv.inv * A
          = hermFuncCalc hA.1 Inv.inv * hermFuncCalc hA.1 id := by rw [hid]
      _ = hermFuncCalc hA.1 (fun _ => 1) := by
            rw [hermFuncCalc_mul]
            exact hermFuncCalc_congr hA.1 fun i =>
              inv_mul_cancel₀ (ne_of_gt (eigenvalues_pos_of_isPD hA i))
      _ = 1 := hermFuncCalc_const_one hA.1
  exact ⟨hL, hR⟩

/-- Tensor product of two strictly positive definite matrices is strictly positive definite. -/
lemma IsPD.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPD A) (hB : IsPD B) :
    IsPD (A ⊗ₘ B) := by
  let S₁ := matSqrtPD hA
  let S₂ := matSqrtPD hB
  let S₁_inv := matInvSqrtPD hA
  let S₂_inv := matInvSqrtPD hB
  have hS₁ : IsPD S₁ := matSqrtPD_isPD hA
  have hS₂ : IsPD S₂ := matSqrtPD_isPD hB
  have hprod : A ⊗ₘ B = (S₁ ⊗ₘ S₂) * (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) * (S₁ ⊗ₘ S₂) := by
    rw [Matrix.mul_one, matTensor_mul, matSqrtPD_sq hA, matSqrtPD_sq hB]
  rw [hprod]
  refine (isPD_one (d₁ * d₂)).conj_invertible (S_inv := S₁_inv ⊗ₘ S₂_inv)
    (isHermitian_matTensor hS₁.1 hS₂.1) ?_
  rw [matTensor_mul, (matSqrtPD_mul_invSqrt hA).2, (matSqrtPD_mul_invSqrt hB).2, matTensor_one]

lemma IsPSD.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊗ₘ B) := by
  let S₁ := matSqrtPSD hA
  let S₂ := matSqrtPSD hB
  have hS₁ : IsPSD S₁ := matSqrtPSD_isPSD hA
  have hS₂ : IsPSD S₂ := matSqrtPSD_isPSD hB
  have hprod : A ⊗ₘ B = (S₁ ⊗ₘ S₂) * (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) * (S₁ ⊗ₘ S₂)ᴴ := by
    rw [Matrix.mul_one, matTensor_conjTranspose, hS₁.1.eq, hS₂.1.eq,
      matTensor_mul, matSqrtPSD_sq hA, matSqrtPSD_sq hB]
  rw [hprod]
  exact (isPSD_one (d₁ * d₂)).conj (S₁ ⊗ₘ S₂)

lemma IsFaithfulExperiment.tensor {h d₁ d₂ : ℕ} {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsFaithfulExperiment X) (hY : IsFaithfulExperiment Y) :
    IsFaithfulExperiment (X ⊗ₑ Y) := by
  intro i
  refine ⟨(hX i).1.matTensor (hY i).1, ?_⟩
  simp [expTensor, matTensor_trace, (hX i).2, (hY i).2]

lemma IsValidExperiment.tensor {h d₁ d₂ : ℕ} {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y) :
    IsValidExperiment (X ⊗ₑ Y) := by
  intro i
  refine ⟨(hX i).1.matTensor (hY i).1, ?_⟩
  simp [expTensor, matTensor_trace, (hX i).2, (hY i).2]

lemma IsFaithfulExperiment.tensorPow {h d : ℕ} {X : Experiment h d}
    (hX : IsFaithfulExperiment X) :
    ∀ n : ℕ, IsFaithfulExperiment (expTensorPow X n)
  | 0 => fun i => ⟨isPD_one 1, by simpa [expTensorPow] using matTensorPow_trace (X i) 0⟩
  | n + 1 => (hX.tensorPow n).tensor hX

/-- Kubo-Ando geometric mean intertwining operator `M = ρ₁^{-1/2} (ρ₁^{1/2} ρ₀ ρ₁^{1/2})^{1/2} ρ₁^{-1/2}`
    for any faithful binary pair `(ρ₀, ρ₁)`: strictly positive definite, satisfies `M ρ₁ M = ρ₀`,
    and commutes with `ρ₁` whenever `ρ₀ ρ₁ = ρ₁ ρ₀`! -/
theorem exists_geomMean_intertwiner {d : ℕ}
    {ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ} (h₀ : IsPD ρ₀) (h₁ : IsPD ρ₁) :
    ∃ (M M_inv : Matrix (Fin d) (Fin d) ℂ),
      IsPD M ∧ IsPD M_inv ∧
      M * M_inv = 1 ∧ M_inv * M = 1 ∧
      M * ρ₁ * M = ρ₀ ∧
      (ρ₀ * ρ₁ = ρ₁ * ρ₀ → M * ρ₁ = ρ₁ * M) := by
  let S₁ := matSqrtPD h₁
  let S₁_inv := matInvSqrtPD h₁
  have hS₁ : IsPD S₁ := matSqrtPD_isPD h₁
  have hS₁_inv : IsPD S₁_inv := matInvSqrtPD_isPD h₁
  have hS₁_mul := matSqrtPD_mul_invSqrt h₁
  have hW : IsPD (S₁ * ρ₀ * S₁) := h₀.conj_invertible hS₁.1 hS₁_mul.2
  let W_sqrt := matSqrtPD hW
  let W_invSqrt := matInvSqrtPD hW
  have hW_sqrt : IsPD W_sqrt := matSqrtPD_isPD hW
  have hW_invSqrt : IsPD W_invSqrt := matInvSqrtPD_isPD hW
  have hW_mul := matSqrtPD_mul_invSqrt hW
  let M := S₁_inv * W_sqrt * S₁_inv
  let M_inv := S₁ * W_invSqrt * S₁
  have hM_pd : IsPD M := hW_sqrt.conj_invertible hS₁_inv.1 hS₁_mul.1
  have hMinv_pd : IsPD M_inv := hW_invSqrt.conj_invertible hS₁.1 hS₁_mul.2
  refine ⟨M, M_inv, hM_pd, hMinv_pd, ?_, ?_, ?_, ?_⟩
  · dsimp [M, M_inv]
    calc
      S₁_inv * W_sqrt * S₁_inv * (S₁ * W_invSqrt * S₁)
          = S₁_inv * (W_sqrt * ((S₁_inv * S₁) * W_invSqrt)) * S₁ := by simp [Matrix.mul_assoc]
      _ = S₁_inv * (W_sqrt * W_invSqrt) * S₁ := by rw [hS₁_mul.2, Matrix.one_mul]
      _ = S₁_inv * S₁ := by rw [hW_mul.1, Matrix.mul_one]
      _ = 1 := hS₁_mul.2
  · dsimp [M, M_inv]
    calc
      S₁ * W_invSqrt * S₁ * (S₁_inv * W_sqrt * S₁_inv)
          = S₁ * (W_invSqrt * ((S₁ * S₁_inv) * W_sqrt)) * S₁_inv := by simp [Matrix.mul_assoc]
      _ = S₁ * (W_invSqrt * W_sqrt) * S₁_inv := by rw [hS₁_mul.1, Matrix.one_mul]
      _ = S₁ * S₁_inv := by rw [hW_mul.2, Matrix.mul_one]
      _ = 1 := hS₁_mul.1
  · dsimp [M]
    have hρ₁_sq : ρ₁ = S₁ * S₁ := (matSqrtPD_sq h₁).symm
    calc
      (S₁_inv * W_sqrt * S₁_inv) * ρ₁ * (S₁_inv * W_sqrt * S₁_inv)
          = S₁_inv * (W_sqrt * (S₁_inv * S₁) * (S₁ * S₁_inv) * W_sqrt) * S₁_inv := by
            conv_lhs => rw [hρ₁_sq]
            simp [Matrix.mul_assoc]
      _ = S₁_inv * (W_sqrt * W_sqrt) * S₁_inv := by
            rw [hS₁_mul.2, hS₁_mul.1, Matrix.mul_one, Matrix.mul_one]
      _ = S₁_inv * (S₁ * ρ₀ * S₁) * S₁_inv := by rw [matSqrtPD_sq hW]
      _ = (S₁_inv * S₁) * ρ₀ * (S₁ * S₁_inv) := by simp [Matrix.mul_assoc]
      _ = ρ₀ := by rw [hS₁_mul.2, hS₁_mul.1, Matrix.one_mul, Matrix.mul_one]
  · intro hcomm
    have hS₁_ρ₁ : S₁ * ρ₁ = ρ₁ * S₁ := commute_hermFuncCalc_of_commute h₁.1 rfl _
    have hS₁inv_ρ₁ : S₁_inv * ρ₁ = ρ₁ * S₁_inv := commute_hermFuncCalc_of_commute h₁.1 rfl _
    have hW_ρ₁ : (S₁ * ρ₀ * S₁) * ρ₁ = ρ₁ * (S₁ * ρ₀ * S₁) := by
      calc
        S₁ * ρ₀ * S₁ * ρ₁ = S₁ * ρ₀ * (S₁ * ρ₁) := by simp [Matrix.mul_assoc]
        _ = S₁ * (ρ₀ * ρ₁) * S₁ := by rw [hS₁_ρ₁]; simp [Matrix.mul_assoc]
        _ = (S₁ * ρ₁) * ρ₀ * S₁ := by rw [hcomm]; simp [Matrix.mul_assoc]
        _ = ρ₁ * (S₁ * ρ₀ * S₁) := by rw [hS₁_ρ₁]; simp [Matrix.mul_assoc]
    have hWsqrt_ρ₁ : W_sqrt * ρ₁ = ρ₁ * W_sqrt :=
      commute_hermFuncCalc_of_commute hW.1 hW_ρ₁ _
    dsimp [M]
    calc
      S₁_inv * W_sqrt * S₁_inv * ρ₁ = S₁_inv * W_sqrt * (S₁_inv * ρ₁) := by simp [Matrix.mul_assoc]
      _ = S₁_inv * (W_sqrt * ρ₁) * S₁_inv := by rw [hS₁inv_ρ₁]; simp [Matrix.mul_assoc]
      _ = (S₁_inv * ρ₁) * W_sqrt * S₁_inv := by rw [hWsqrt_ρ₁]; simp [Matrix.mul_assoc]
      _ = ρ₁ * (S₁_inv * W_sqrt * S₁_inv) := by rw [hS₁inv_ρ₁]; simp [Matrix.mul_assoc]

/-! ## 3. Five-Step Root-Fidelity Trace Identity, Kraus Intertwining & Irreducibility -/

lemma trace_mul_psd_re_nonneg {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) (hA : IsPSD A) :
    0 ≤ (Matrix.trace (ρ * A)).re := by
  let S := matSqrtPSD hρ
  have hS : IsPSD S := matSqrtPSD_isPSD hρ
  have hcyc : Matrix.trace (ρ * A) = Matrix.trace (S * A * Sᴴ) := by
    conv_lhs => rw [← matSqrtPSD_sq hρ]
    conv_rhs => rw [hS.1.eq]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm S (S * A)]
  rw [hcyc]
  exact (hA.conj S).trace_re_nonneg

lemma eq_zero_of_isPD_trace_mul_psd_re_zero {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPD ρ) (hA : IsPSD A) (htr : (Matrix.trace (ρ * A)).re = 0) :
    A = 0 := by
  let S := matSqrtPD hρ
  let S_inv := matInvSqrtPD hρ
  have hS : IsPD S := matSqrtPD_isPD hρ
  have hS_mul := matSqrtPD_mul_invSqrt hρ
  have hcyc : Matrix.trace (ρ * A) = Matrix.trace (S * A * Sᴴ) := by
    conv_lhs => rw [← matSqrtPD_sq hρ]
    conv_rhs => rw [hS.1.eq]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm S (S * A)]
  rw [hcyc] at htr
  let B := S * A * Sᴴ
  have hB : IsPSD B := hA.conj S
  have hB_diag : ∀ i : Fin d, (B i i).re = 0 := by
    have hsum : ∑ i : Fin d, (B i i).re = 0 := by
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hB.diag_re_nonneg j)).mp hsum i
      (Finset.mem_univ i)
  have hB_zero : B = 0 := by
    have hker : ∀ x : Fin d → ℂ, (vecQuad B x).re = 0 → B *ᵥ x = 0 := by
      intro x hx
      by_contra hne
      let y := B *ᵥ x
      have hy_pos : 0 < ∑ i : Fin d, Complex.normSq (y i) := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
        exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (y i))
          ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
      have hpoly : ∀ t : ℝ,
          0 ≤ 2 * t * (∑ i : Fin d, Complex.normSq (y i)) + t ^ 2 * (vecQuad B y).re := by
        intro t
        have hq := hB.2 (x + (t : ℂ) • y)
        have hexp : (vecQuad B (x + (t : ℂ) • y)).re =
            (vecQuad B x).re + 2 * t * (∑ i : Fin d, Complex.normSq (y i)) +
            t ^ 2 * (vecQuad B y).re := by
          have h1 : vecQuad B (x + (t : ℂ) • y) =
              vecQuad B x + (t : ℂ) * (star x ⬝ᵥ (B *ᵥ y) + star y ⬝ᵥ y) +
              ((t ^ 2 : ℝ) : ℂ) * vecQuad B y := by
            simp only [vecQuad, mulVec_add, mulVec_smul, star_add, star_smul,
              add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
            change _ = _ + (t : ℂ) * (star x ⬝ᵥ (B *ᵥ y) + star y ⬝ᵥ (B *ᵥ x)) + _
            push_cast; ring
          have hxy : star x ⬝ᵥ (B *ᵥ y) = star y ⬝ᵥ y := by
            have hstar : star x ᵥ* B = star (Bᴴ *ᵥ x) := by
              ext j
              simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
                star_sum, star_mul', star_star]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [dotProduct_mulVec, hstar, hB.1.eq]
          have hyy : (star y ⬝ᵥ y).re = ∑ i : Fin d, Complex.normSq (y i) := by
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
          rw [h1, hxy]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hyy]
          ring
        linarith [hq, hexp, hx]
      have hBy_nn : 0 ≤ (vecQuad B y).re := hB.2 y
      by_cases hBy0 : (vecQuad B y).re = 0
      · have h1 := hpoly (-1); rw [hBy0] at h1; linarith
      · have hBy_pos : 0 < (vecQuad B y).re := lt_of_le_of_ne hBy_nn (Ne.symm hBy0)
        let t₀ := -(∑ i : Fin d, Complex.normSq (y i)) / (vecQuad B y).re
        have h1 := hpoly t₀
        have hs : 2 * t₀ * (∑ i : Fin d, Complex.normSq (y i)) + t₀ ^ 2 * (vecQuad B y).re =
            -((∑ i : Fin d, Complex.normSq (y i)) ^ 2 / (vecQuad B y).re) := by
          dsimp [t₀]; field_simp [ne_of_gt hBy_pos]; ring
        rw [hs] at h1
        have hpos : 0 < (∑ i : Fin d, Complex.normSq (y i)) ^ 2 / (vecQuad B y).re :=
          div_pos (sq_pos_of_pos hy_pos) hBy_pos
        linarith
    ext i j
    have hcol : B *ᵥ Pi.single j 1 = 0 := by
      apply hker
      rw [vecQuad_stdBasis]
      exact hB_diag j
    have hij := congrFun hcol i
    simpa [mulVec_single_one] using hij
  have hSH : Sᴴ = S := hS.1.eq
  calc
    A = 1 * A * 1 := by simp
    _ = (S_inv * S) * A * (Sᴴ * S_inv) := by rw [hS_mul.2, hSH, hS_mul.1]
    _ = S_inv * B * S_inv := by dsimp [B]; simp [Matrix.mul_assoc]
    _ = 0 := by rw [hB_zero]; simp

/-- **Five-Step Pure Trace Identity for Root-Fidelity Data Processing**:
    `∑ k, Tr(ρ₁ (M_T K_k - K_k M_E)ᴴ N_T (M_T K_k - K_k M_E)) = 2 Tr(σ₁ M_T) - 2 Tr(ρ₁ M_E)`. -/
theorem root_fidelity_five_step_trace_identity {d₁ d₂ : ℕ}
    (Φ : CPTPMap d₁ d₂)
    {ρ₀ ρ₁ M_E : Matrix (Fin d₁) (Fin d₁) ℂ}
    {σ₀ σ₁ M_T N_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hME : M_E.IsHermitian) (hMT : M_T.IsHermitian)
    (hMN : M_T * N_T = 1) (hNM : N_T * M_T = 1)
    (hρ₀ : M_E * ρ₁ * M_E = ρ₀) (hσ₀ : M_T * σ₁ * M_T = σ₀)
    (hΦ₀ : Φ.apply ρ₀ = σ₀) (hΦ₁ : Φ.apply ρ₁ = σ₁) :
    (∑ k : Fin Φ.r,
      Matrix.trace (ρ₁ * ((M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T * (M_T * Φ.K k - Φ.K k * M_E)))) =
    2 * Matrix.trace (σ₁ * M_T) - 2 * Matrix.trace (ρ₁ * M_E) := by
  have hexpand : ∀ k : Fin Φ.r,
      (M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T * (M_T * Φ.K k - Φ.K k * M_E) =
      (Φ.K k)ᴴ * M_T * Φ.K k - (Φ.K k)ᴴ * Φ.K k * M_E -
      M_E * (Φ.K k)ᴴ * Φ.K k + M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E := by
    intro k
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hMT.eq, hME.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    have ht1 : (Φ.K k)ᴴ * M_T * N_T * (M_T * Φ.K k) = (Φ.K k)ᴴ * M_T * Φ.K k := by
      calc
        (Φ.K k)ᴴ * M_T * N_T * (M_T * Φ.K k)
            = (Φ.K k)ᴴ * ((M_T * N_T) * M_T) * Φ.K k := by simp [Matrix.mul_assoc]
        _ = (Φ.K k)ᴴ * M_T * Φ.K k := by rw [hMN, Matrix.one_mul]
    have ht2 : (Φ.K k)ᴴ * M_T * N_T * (Φ.K k * M_E) = (Φ.K k)ᴴ * Φ.K k * M_E := by
      calc
        (Φ.K k)ᴴ * M_T * N_T * (Φ.K k * M_E)
            = (Φ.K k)ᴴ * (M_T * N_T) * Φ.K k * M_E := by simp [Matrix.mul_assoc]
        _ = (Φ.K k)ᴴ * Φ.K k * M_E := by rw [hMN, Matrix.mul_one]
    have ht3 : M_E * (Φ.K k)ᴴ * N_T * (M_T * Φ.K k) = M_E * (Φ.K k)ᴴ * Φ.K k := by
      calc
        M_E * (Φ.K k)ᴴ * N_T * (M_T * Φ.K k)
            = M_E * (Φ.K k)ᴴ * (N_T * M_T) * Φ.K k := by simp [Matrix.mul_assoc]
        _ = M_E * (Φ.K k)ᴴ * Φ.K k := by rw [hNM, Matrix.mul_one]
    have ht4 : M_E * (Φ.K k)ᴴ * N_T * (Φ.K k * M_E) = M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E := by
      simp [Matrix.mul_assoc]
    rw [ht1, ht2, ht3, ht4]
    abel
  simp_rw [hexpand, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS1 : (∑ k : Fin Φ.r, Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * M_T * Φ.K k))) =
      Matrix.trace (σ₁ * M_T) := by
    rw [← hΦ₁, Φ.trace_apply_mul ρ₁ M_T, CPTPMap.dualApply, Matrix.mul_sum, trace_sum]
  have hS2 : (∑ k : Fin Φ.r, Matrix.trace (ρ₁ * ((Φ.K k)ᴴ * Φ.K k * M_E))) =
      Matrix.trace (ρ₁ * M_E) := by
    have hc : ∀ k : Fin Φ.r, ρ₁ * ((Φ.K k)ᴴ * Φ.K k * M_E) = ρ₁ * ((Φ.K k)ᴴ * Φ.K k) * M_E :=
      fun _ => by simp [Matrix.mul_assoc]
    simp_rw [hc, ← trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum, Φ.trace_preserving, Matrix.mul_one]
  have hS3 : (∑ k : Fin Φ.r, Matrix.trace (ρ₁ * (M_E * (Φ.K k)ᴴ * Φ.K k))) =
      Matrix.trace (ρ₁ * M_E) := by
    have hc : ∀ k : Fin Φ.r, ρ₁ * (M_E * (Φ.K k)ᴴ * Φ.K k) = (ρ₁ * M_E) * ((Φ.K k)ᴴ * Φ.K k) :=
      fun _ => by simp [Matrix.mul_assoc]
    simp_rw [hc, ← trace_sum, ← Matrix.mul_sum, Φ.trace_preserving, Matrix.mul_one]
  have hS4 : (∑ k : Fin Φ.r, Matrix.trace (ρ₁ * (M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E))) =
      Matrix.trace (σ₁ * M_T) := by
    have hc : ∀ k : Fin Φ.r,
        Matrix.trace (ρ₁ * (M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E)) =
        Matrix.trace (ρ₀ * ((Φ.K k)ᴴ * N_T * Φ.K k)) := by
      intro k
      calc
        Matrix.trace (ρ₁ * (M_E * (Φ.K k)ᴴ * N_T * Φ.K k * M_E))
            = Matrix.trace ((ρ₁ * M_E * ((Φ.K k)ᴴ * N_T * Φ.K k)) * M_E) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace (M_E * (ρ₁ * M_E * ((Φ.K k)ᴴ * N_T * Φ.K k))) :=
              Matrix.trace_mul_comm _ M_E
        _ = Matrix.trace ((M_E * ρ₁ * M_E) * ((Φ.K k)ᴴ * N_T * Φ.K k)) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace (ρ₀ * ((Φ.K k)ᴴ * N_T * Φ.K k)) := by rw [hρ₀]
    simp_rw [hc]
    rw [← trace_sum, ← Matrix.mul_sum]
    change Matrix.trace (ρ₀ * Φ.dualApply N_T) = Matrix.trace (σ₁ * M_T)
    rw [← Φ.trace_apply_mul ρ₀ N_T, hΦ₀, ← hσ₀]
    calc
      Matrix.trace (M_T * σ₁ * M_T * N_T)
          = Matrix.trace (M_T * σ₁ * (M_T * N_T)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (M_T * σ₁) := by rw [hMN, Matrix.mul_one]
      _ = Matrix.trace (σ₁ * M_T) := Matrix.trace_mul_comm M_T σ₁
  rw [hS1, hS2, hS3, hS4]
  ring

/-- Root-fidelity monotonicity under physical `CPTPMap` channels:
    `(Tr(ρ₁ M_E)).re ≤ (Tr(σ₁ M_T)).re`. -/
theorem root_fidelity_monotone_cptp {d₁ d₂ : ℕ}
    (Φ : CPTPMap d₁ d₂)
    {ρ₀ ρ₁ M_E : Matrix (Fin d₁) (Fin d₁) ℂ}
    {σ₀ σ₁ M_T N_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : IsPSD ρ₁) (hME : M_E.IsHermitian) (hMT : M_T.IsHermitian)
    (hNT : IsPSD N_T) (hMN : M_T * N_T = 1) (hNM : N_T * M_T = 1)
    (hρ₀ : M_E * ρ₁ * M_E = ρ₀) (hσ₀ : M_T * σ₁ * M_T = σ₀)
    (hΦ₀ : Φ.apply ρ₀ = σ₀) (hΦ₁ : Φ.apply ρ₁ = σ₁) :
    (Matrix.trace (ρ₁ * M_E)).re ≤ (Matrix.trace (σ₁ * M_T)).re := by
  have hid := root_fidelity_five_step_trace_identity Φ hME hMT hMN hNM hρ₀ hσ₀ hΦ₀ hΦ₁
  have hre := congrArg Complex.re hid
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at hre
  have hnn : 0 ≤ ∑ k : Fin Φ.r,
      (Matrix.trace (ρ₁ * ((M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T *
        (M_T * Φ.K k - Φ.K k * M_E)))).re := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hD : IsPSD ((M_T * Φ.K k - Φ.K k * M_E)ᴴ * N_T * (M_T * Φ.K k - Φ.K k * M_E)) := by
      simpa using hNT.conj (M_T * Φ.K k - Φ.K k * M_E)ᴴ
    exact trace_mul_psd_re_nonneg hρ₁ hD
  linarith

/-- **Root-Fidelity Equality Kraus Spectral Intertwining Rigidity Lemma**:
    When `IsPD ρ₁`, `IsPD N_T`, and `(Tr(σ₁ M_T)).re = (Tr(ρ₁ M_E)).re`, every Kraus operator
    satisfies `M_T * Φ.K k = Φ.K k * M_E`! -/
theorem kraus_intertwining_of_fidelity_eq {d₁ d₂ : ℕ}
    (Φ : CPTPMap d₁ d₂)
    {ρ₀ ρ₁ M_E : Matrix (Fin d₁) (Fin d₁) ℂ}
    {σ₀ σ₁ M_T N_T : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : IsPD ρ₁) (hME : M_E.IsHermitian) (hMT : M_T.IsHermitian)
    (hNT : IsPD N_T) (hMN : M_T * N_T = 1) (hNM : N_T * M_T = 1)
    (hρ₀ : M_E * ρ₁ * M_E = ρ₀) (hσ₀ : M_T * σ₁ * M_T = σ₀)
    (hΦ₀ : Φ.apply ρ₀ = σ₀) (hΦ₁ : Φ.apply ρ₁ = σ₁)
    (hfeq : (Matrix.trace (σ₁ * M_T)).re = (Matrix.trace (ρ₁ * M_E)).re) :
    ∀ k : Fin Φ.r, M_T * Φ.K k = Φ.K k * M_E := by
  have hid := root_fidelity_five_step_trace_identity Φ hME hMT hMN hNM hρ₀ hσ₀ hΦ₀ hΦ₁
  have hre := congrArg Complex.re hid
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, hfeq, sub_self] at hre
  intro k
  let Δ := M_T * Φ.K k - Φ.K k * M_E
  have hD_psd : ∀ j : Fin Φ.r,
      IsPSD ((M_T * Φ.K j - Φ.K j * M_E)ᴴ * N_T * (M_T * Φ.K j - Φ.K j * M_E)) :=
    fun j => by simpa using hNT.isPSD.conj (M_T * Φ.K j - Φ.K j * M_E)ᴴ
  have hk0 : (Matrix.trace (ρ₁ * (Δᴴ * N_T * Δ))).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      trace_mul_psd_re_nonneg hρ₁.isPSD (hD_psd j))).mp hre k (Finset.mem_univ k)
  have hmat0 : Δᴴ * N_T * Δ = 0 :=
    eq_zero_of_isPD_trace_mul_psd_re_zero hρ₁ (hD_psd k) hk0
  have hΔ0 : Δ = 0 := by
    ext i j
    by_contra hne
    have hcol : Δ *ᵥ Pi.single j 1 ≠ 0 := by
      intro hz
      have h1 := congrFun hz i
      have h2 : Δ i j = 0 := by simpa [mulVec_single_one] using h1
      exact hne h2
    have hpos : 0 < (vecQuad N_T (Δ *ᵥ Pi.single j 1)).re := hNT.2 _ hcol
    have hq : vecQuad (Δᴴ * N_T * Δ) (Pi.single j 1) = vecQuad N_T (Δ *ᵥ Pi.single j 1) := by
      have h1 := vecQuad_conj Δᴴ N_T (Pi.single j 1)
      simpa using h1
    rw [hmat0, vecQuad_zero] at hq
    rw [← hq] at hpos
    simp at hpos
  exact sub_eq_zero.mp hΔ0

/-! ### Universal Irreducibility Criterion for Simple-Spectrum Connected-Graph Experiments -/

/-- An `h`-hypothesis quantum experiment is irreducible if its joint commutant consists exclusively
    of scalar multiples of the identity matrix. -/
def IsIrreducibleExperiment {h d : ℕ} (X : Experiment h d) : Prop :=
  ∀ C : Matrix (Fin d) (Fin d) ℂ, (∀ i : Fin h, C * X i = X i * C) → ∃ α : ℂ, C = α • 1

/-- Universal two-state irreducibility criterion: if `X = ![M B M, B]` where `M = diag(m)` has
    strictly positive pairwise-distinct diagonal entries, `IsPD B`, and every site `i : Fin d` is
    connected to `i₀` in the nonzero off-diagonal graph of `B`, then `IsIrreducibleExperiment X`! -/
theorem isIrreducible_of_simple_diag_and_connected {d : ℕ}
    {m : Fin d → ℝ} (hm_pos : ∀ i, 0 < m i) (hm_inj : Function.Injective m)
    {B : Matrix (Fin d) (Fin d) ℂ} (hB : IsPD B)
    (i₀ : Fin d) (hconn : ∀ i : Fin d, Relation.ReflTransGen (fun u v => B u v ≠ 0) i₀ i) :
    IsIrreducibleExperiment
      (![diagonal (fun i => (m i : ℂ)) * B * diagonal (fun i => (m i : ℂ)), B] : Experiment 2 d) := by
  let M : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (m i : ℂ))
  have hMH : M.IsHermitian := isHermitian_diagonal_real m
  let M_inv : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (((m i)⁻¹ : ℝ) : ℂ))
  have hMinv_pd : IsPD M_inv := isPD_diagonal_real (fun i => inv_pos.mpr (hm_pos i))
  have hMM : M * M_inv = 1 ∧ M_inv * M = 1 := by
    constructor <;> (
      dsimp [M, M_inv]
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        have hne : (m i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hm_pos i))
        push_cast
        simp [mul_inv_cancel₀ hne, inv_mul_cancel₀ hne]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h])
  have hinv_unitary : ∀ U : Matrix (Fin d) (Fin d) ℂ,
      U.IsHermitian → U * U = 1 → U * (M * B * M) = (M * B * M) * U → U * B = B * U →
      M * U = U * M := by
    intro U hUH hU2 hUA hUB
    let ΦU : CPTPMap d d :=
      { r := 1
        K := fun _ => U
        trace_preserving := by rw [Fin.sum_univ_one, hUH.eq, hU2] }
    have happly : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, U * ρ = ρ * U → ΦU.apply ρ = ρ := by
      intro ρ hcomm
      unfold CPTPMap.apply
      dsimp only [ΦU]
      rw [Fin.sum_univ_one, hUH.eq, hcomm, Matrix.mul_assoc, hU2, Matrix.mul_one]
    exact kraus_intertwining_of_fidelity_eq ΦU hB hMH hMH hMinv_pd hMM.1 hMM.2
      rfl rfl (happly _ hUA) (happly _ hUB) rfl 0
  have hHerm_scalar : ∀ H : Matrix (Fin d) (Fin d) ℂ,
      H.IsHermitian → H * (M * B * M) = (M * B * M) * H → H * B = B * H →
      ∃ r : ℝ, H = (r : ℂ) • 1 := by
    intro H hHH hHA hHB
    have hHM : H * M = M * H := by
      let Pμ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun μ =>
        hermFuncCalc hHH (fun x => if x = μ then 1 else 0)
      have hP_comm : ∀ μ : ℝ, M * Pμ μ = Pμ μ * M := by
        intro μ
        let fμ : ℝ → ℝ := fun x => if x = μ then 1 else -1
        let Uμ := hermFuncCalc hHH fμ
        have hUμH : Uμ.IsHermitian := hermFuncCalc_isHermitian hHH fμ
        have hUμ2 : Uμ * Uμ = 1 := by
          dsimp [Uμ]
          rw [hermFuncCalc_mul,
              hermFuncCalc_congr hHH (g := fun _ => 1) (fun i => by dsimp [fμ]; split_ifs <;> norm_num),
              hermFuncCalc_const_one]
        have hUM : M * Uμ = Uμ * M := hinv_unitary Uμ hUμH hUμ2
          (commute_hermFuncCalc_of_commute hHH hHA fμ)
          (commute_hermFuncCalc_of_commute hHH hHB fμ)
        have hPU : Pμ μ = (2⁻¹ : ℂ) • (Uμ + 1) := by
          have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = hermFuncCalc hHH (fun _ => 1) :=
            (hermFuncCalc_const_one hHH).symm
          conv_rhs => rw [h1]
          dsimp [Pμ, Uμ, hermFuncCalc]
          ext a b
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
            Finset.sum_mul, diagonal_apply, smul_eq_mul]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hkl : l = k
          · subst hkl
            by_cases he : hHH.eigenvalues l = μ
            · simp [fμ, he]; ring
            · simp [fμ, he]
          · simp [hkl]
        rw [hPU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hUM]
      let S_eigs := Finset.univ.image hHH.eigenvalues
      have hH_decomp : H = ∑ μ ∈ S_eigs, (μ : ℂ) • Pμ μ := by
        have hid : H = hermFuncCalc hHH id := (hermFuncCalc_id hHH).symm
        rw [hid]
        have hdiag_sum :
            diagonal (fun i => (hHH.eigenvalues i : ℂ)) =
            ∑ μ ∈ S_eigs, (μ : ℂ) • diagonal (fun i => (((if hHH.eigenvalues i = μ then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single (hHH.eigenvalues i)]
            · simp
            · intro μ _ hne; simp [Ne.symm hne]
            · intro hm; exact False.elim (hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          · simp [diagonal_apply_ne _ hij]
        change (hHH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            diagonal (fun i => (hHH.eigenvalues i : ℂ)) *
            (hHH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ =
          ∑ μ ∈ S_eigs, (μ : ℂ) •
            ((hHH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
              diagonal (fun i => (((if hHH.eigenvalues i = μ then (1 : ℝ) else 0) : ℝ) : ℂ)) *
              (hHH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        rw [hdiag_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hH_decomp, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, (hP_comm μ).symm]
    have hH_diag : ∀ i j : Fin d, i ≠ j → H i j = 0 := by
      intro i j hij
      have h1 := congrFun (congrFun hHM i) j
      dsimp [M] at h1
      rw [mul_diagonal, diagonal_mul] at h1
      by_contra hne
      have hmeq : (m j : ℂ) = (m i : ℂ) := by
        apply mul_left_cancel₀ hne
        rw [h1, mul_comm]
      exact hij (hm_inj (Complex.ofReal_injective hmeq)).symm
    have hH_const : ∀ i : Fin d, H i i = H i₀ i₀ := by
      intro i
      induction (hconn i) with
      | refl => rfl
      | @tail u v _ huv ih =>
        have h1 := congrFun (congrFun hHB u) v
        simp only [Matrix.mul_apply] at h1
        rw [Finset.sum_eq_single u, Finset.sum_eq_single v] at h1
        · have hv_eq : H v v = H u u := by
            apply mul_left_cancel₀ huv
            rw [← h1, mul_comm]
          rw [hv_eq, ih]
        · intro x _ hxv; simp [hH_diag x v hxv]
        · intro h; exact False.elim (h (Finset.mem_univ v))
        · intro x _ hxu; simp [hH_diag u x (Ne.symm hxu)]
        · intro h; exact False.elim (h (Finset.mem_univ u))
    refine ⟨(H i₀ i₀).re, ?_⟩
    have him0 : (H i₀ i₀).im = 0 := isHermitian_diag_im_zero hHH i₀
    have hH0 : H i₀ i₀ = ((H i₀ i₀).re : ℂ) := by
      apply Complex.ext <;> simp [him0]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [hH_const i, hH0]
      simp
    · simp [hH_diag i j hij, Matrix.one_apply_ne hij]
  intro C hC
  have hCA : C * (M * B * M) = (M * B * M) * C := hC 0
  have hCB : C * B = B * C := hC 1
  have hAH : (M * B * M).IsHermitian := (isPD_conj_pos_diag hB hm_pos).1
  have hCA_star : Cᴴ * (M * B * M) = (M * B * M) * Cᴴ := by
    have h := congrArg conjTranspose hCA
    simp only [conjTranspose_mul, hAH.eq] at h
    exact h.symm
  have hCB_star : Cᴴ * B = B * Cᴴ := by
    have h := congrArg conjTranspose hCB
    simp only [conjTranspose_mul, hB.1.eq] at h
    exact h.symm
  let H₁ : Matrix (Fin d) (Fin d) ℂ := (2⁻¹ : ℂ) • (C + Cᴴ)
  let H₂ : Matrix (Fin d) (Fin d) ℂ := (-(Complex.I * 2⁻¹)) • (C - Cᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [IsHermitian]
    change ((2⁻¹ : ℂ) • (C + Cᴴ))ᴴ = (2⁻¹ : ℂ) • (C + Cᴴ)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    have hs : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
    rw [hs, add_comm]
  have hH₂ : H₂.IsHermitian := by
    rw [IsHermitian]
    change ((-(Complex.I * 2⁻¹)) • (C - Cᴴ))ᴴ = (-(Complex.I * 2⁻¹)) • (C - Cᴴ)
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have hs : star (-(Complex.I * 2⁻¹)) = Complex.I * 2⁻¹ := by simp
    have hneg : (Complex.I * 2⁻¹) • (Cᴴ - C) = (-(Complex.I * 2⁻¹)) • (C - Cᴴ) := by
      rw [← neg_sub C Cᴴ, smul_neg, ← neg_smul]
    rw [hs, hneg]
  obtain ⟨r₁, hr₁⟩ := hHerm_scalar H₁ hH₁
    (by dsimp [H₁]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hCA, hCA_star])
    (by dsimp [H₁]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hCB, hCB_star])
  obtain ⟨r₂, hr₂⟩ := hHerm_scalar H₂ hH₂
    (by dsimp [H₂]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hCA, hCA_star])
    (by dsimp [H₂]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hCB, hCB_star])
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hII : Complex.I * -(Complex.I * 2⁻¹) = (2⁻¹ : ℂ) := by
    calc
      Complex.I * -(Complex.I * 2⁻¹) = -(Complex.I * Complex.I) * 2⁻¹ := by ring
      _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
  have hC_eq : C = H₁ + Complex.I • H₂ := by
    change C = (2⁻¹ : ℂ) • (C + Cᴴ) + Complex.I • ((-(Complex.I * 2⁻¹)) • (C - Cᴴ))
    rw [smul_smul, hII, smul_add, smul_sub, add_add_sub_cancel, ← two_smul ℂ ((2⁻¹ : ℂ) • C),
      smul_smul]
    norm_num
  rw [hC_eq, hr₁, hr₂, smul_smul, ← add_smul]

/-! ## 4. Zero-Spectral-Theorem Explicit 1-Term + 2-Term Kraus Intertwining Engine -/

/-- Size of the equal-defect fiber `{x : Fin D | w x = w b}`. -/
def defectFiberCard {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W) (b : Fin D) : ℕ :=
  (Finset.univ.filter (fun x : Fin D => w x = w b)).card

lemma defectFiberCard_pos {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W) (b : Fin D) :
    0 < defectFiberCard w b :=
  Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩

lemma defectFiberCard_le {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W) (b : Fin D) :
    defectFiberCard w b ≤ D := by
  have h := Finset.card_le_univ (Finset.univ.filter (fun x : Fin D => w x = w b))
  simpa [defectFiberCard] using h

lemma defectFiberCard_congr {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W)
    {a b : Fin D} (hab : w a = w b) :
    defectFiberCard w a = defectFiberCard w b := by
  simp only [defectFiberCard, hab]

/-- Baseline Choi diagonal weight `1 / N_{w(b)}` when `w a = w b`, and `0` otherwise. -/
def choiBaseDiag {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W) (a b : Fin D) : ℝ :=
  if w a = w b then (1 : ℝ) / (defectFiberCard w b : ℝ) else 0

lemma sum_choiBaseDiag_col {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W) (b : Fin D) :
    (∑ a : Fin D, choiBaseDiag w a b) = 1 := by
  unfold choiBaseDiag
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (defectFiberCard w b : ℝ) * ((1 : ℝ) / (defectFiberCard w b : ℝ)) = 1
  have hne : (defectFiberCard w b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (defectFiberCard_pos w b))
  exact mul_one_div_cancel hne

lemma sum_choiBaseDiag_const_diag {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W)
    (c : ℝ) (a : Fin D) :
    (∑ b : Fin D, choiBaseDiag w a b * c) = c := by
  have hcongr : ∀ b : Fin D, choiBaseDiag w a b = choiBaseDiag w b a := by
    intro b
    unfold choiBaseDiag
    by_cases h : w a = w b
    · rw [defectFiberCard_congr w h]
      simp [h]
    · have h' : w b ≠ w a := fun hba => h hba.symm
      simp [h, h']
  simp_rw [hcongr, ← Finset.sum_mul, sum_choiBaseDiag_col w a, one_mul]

/-- Active upper-triangular off-diagonal target pairs `{(u, v) | u < v ∧ Z u v ≠ 0}`. -/
def choiOffPairs {D : ℕ} (Z : Matrix (Fin D) (Fin D) ℝ) : Finset (Fin D × Fin D) :=
  Finset.univ.filter (fun uv : Fin D × Fin D => uv.1 < uv.2 ∧ Z uv.1 uv.2 ≠ 0)

/-- Signed real signum `±1` with `(choiSign x) ^ 2 = 1` and `|x| * choiSign x = x`. -/
def choiSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

lemma choiSign_mul_self (x : ℝ) : choiSign x * choiSign x = 1 := by
  unfold choiSign
  split_ifs <;> norm_num

lemma abs_mul_choiSign (x : ℝ) : |x| * choiSign x = x := by
  unfold choiSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

/-- Off-diagonal perturbation ratio `Z_{u, v} / R_{i(u,v), j(u,v)}` on active pairs. -/
def choiAlpha {D : ℕ} (R Z : Matrix (Fin D) (Fin D) ℝ)
    (sup : Fin D → Fin D → Fin D × Fin D) (uv : Fin D × Fin D) : ℝ :=
  if uv ∈ choiOffPairs Z then
    Z uv.1 uv.2 / R (sup uv.1 uv.2).1 (sup uv.1 uv.2).2
  else 0

/-- Total diagonal weight borrowed from Choi position `(a, b)` by all 2-term Kraus operators. -/
def choiBorrowed {D : ℕ} (R Z : Matrix (Fin D) (Fin D) ℝ)
    (sup : Fin D → Fin D → Fin D × Fin D) (a b : Fin D) : ℝ :=
  (∑ uv ∈ choiOffPairs Z,
    if uv.1 = a ∧ (sup uv.1 uv.2).1 = b then |choiAlpha R Z sup uv| else 0) +
  (∑ uv ∈ choiOffPairs Z,
    if uv.2 = a ∧ (sup uv.1 uv.2).2 = b then |choiAlpha R Z sup uv| else 0)

/-- Residual diagonal Choi weight `d_{a, b} = choiBaseDiag(a, b) - choiBorrowed(a, b)`. -/
def choiResDiag {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W)
    (R Z : Matrix (Fin D) (Fin D) ℝ) (sup : Fin D → Fin D → Fin D × Fin D)
    (a b : Fin D) : ℝ :=
  choiBaseDiag w a b - choiBorrowed R Z sup a b

lemma choiBorrowed_eq_zero_of_defect_ne {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W)
    (R Z : Matrix (Fin D) (Fin D) ℝ) (sup : Fin D → Fin D → Fin D × Fin D)
    (hsup_w : ∀ uv ∈ choiOffPairs Z,
      w (sup uv.1 uv.2).1 = w uv.1 ∧ w (sup uv.1 uv.2).2 = w uv.2)
    {a b : Fin D} (hne : w a ≠ w b) :
    choiBorrowed R Z sup a b = 0 := by
  unfold choiBorrowed
  have h1 : (∑ uv ∈ choiOffPairs Z,
      if uv.1 = a ∧ (sup uv.1 uv.2).1 = b then |choiAlpha R Z sup uv| else 0) = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hc : ¬(uv.1 = a ∧ (sup uv.1 uv.2).1 = b) := by
      rintro ⟨rfl, hb⟩
      have hw := (hsup_w uv huv).1
      rw [hb] at hw
      exact hne hw.symm
    simp [hc]
  have h2 : (∑ uv ∈ choiOffPairs Z,
      if uv.2 = a ∧ (sup uv.1 uv.2).2 = b then |choiAlpha R Z sup uv| else 0) = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hc : ¬(uv.2 = a ∧ (sup uv.1 uv.2).2 = b) := by
      rintro ⟨rfl, hb⟩
      have hw := (hsup_w uv huv).2
      rw [hb] at hw
      exact hne hw.symm
    simp [hc]
  rw [h1, h2, add_zero]

lemma choiResDiag_nonneg_of_bound {D : ℕ} {W : Type*} [DecidableEq W] (w : Fin D → W)
    (R Z : Matrix (Fin D) (Fin D) ℝ) (sup : Fin D → Fin D → Fin D × Fin D)
    (hsup_w : ∀ uv ∈ choiOffPairs Z,
      w (sup uv.1 uv.2).1 = w uv.1 ∧ w (sup uv.1 uv.2).2 = w uv.2)
    (hbnd : ∀ uv ∈ choiOffPairs Z,
      |Z uv.1 uv.2 / R (sup uv.1 uv.2).1 (sup uv.1 uv.2).2| ≤ 1 / (2 * (D : ℝ) ^ 2))
    (a b : Fin D) :
    0 ≤ choiResDiag w R Z sup a b := by
  by_cases hwab : w a = w b
  · have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos a).ne')
    have hcard_pos : (0 : ℝ) < (defectFiberCard w b : ℝ) :=
      Nat.cast_pos.mpr (defectFiberCard_pos w b)
    have hcard_le : (defectFiberCard w b : ℝ) ≤ (D : ℝ) :=
      Nat.cast_le.mpr (defectFiberCard_le w b)
    have hbase : 1 / (D : ℝ) ≤ choiBaseDiag w a b := by
      unfold choiBaseDiag
      simp only [hwab, ↓reduceIte]
      exact one_div_le_one_div_of_le hcard_pos hcard_le
    let c : ℝ := 1 / (2 * (D : ℝ) ^ 2)
    have hc_nn : 0 ≤ c := by positivity
    have hα_le : ∀ uv ∈ choiOffPairs Z, |choiAlpha R Z sup uv| ≤ c := by
      intro uv huv
      unfold choiAlpha
      simp only [huv, ↓reduceIte]
      exact hbnd uv huv
    have hS1 : (∑ uv ∈ choiOffPairs Z,
        if uv.1 = a ∧ (sup uv.1 uv.2).1 = b then |choiAlpha R Z sup uv| else 0) ≤
        (D : ℝ) * c := by
      calc
        (∑ uv ∈ choiOffPairs Z,
            if uv.1 = a ∧ (sup uv.1 uv.2).1 = b then |choiAlpha R Z sup uv| else 0)
            ≤ ∑ uv ∈ choiOffPairs Z, if uv.1 = a then c else 0 := by
              refine Finset.sum_le_sum fun uv huv => ?_
              split_ifs with h12 h1
              · exact hα_le uv huv
              · exact absurd h12.1 h1
              · exact hc_nn
              · exact le_refl 0
        _ ≤ ∑ uv : Fin D × Fin D, if uv.1 = a then c else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun uv => by
                split_ifs
                · exact hc_nn
                · exact le_refl 0
        _ = (D : ℝ) * c := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
              · simp [Finset.sum_const, nsmul_eq_mul]
              · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
              · intro h; exact False.elim (h (Finset.mem_univ a))
    have hS2 : (∑ uv ∈ choiOffPairs Z,
        if uv.2 = a ∧ (sup uv.1 uv.2).2 = b then |choiAlpha R Z sup uv| else 0) ≤
        (D : ℝ) * c := by
      calc
        (∑ uv ∈ choiOffPairs Z,
            if uv.2 = a ∧ (sup uv.1 uv.2).2 = b then |choiAlpha R Z sup uv| else 0)
            ≤ ∑ uv ∈ choiOffPairs Z, if uv.2 = a then c else 0 := by
              refine Finset.sum_le_sum fun uv huv => ?_
              split_ifs with h12 h1
              · exact hα_le uv huv
              · exact absurd h12.1 h1
              · exact hc_nn
              · exact le_refl 0
        _ ≤ ∑ uv : Fin D × Fin D, if uv.2 = a then c else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun uv => by
                split_ifs
                · exact hc_nn
                · exact le_refl 0
        _ = (D : ℝ) * c := by
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single a]
              · simp [Finset.sum_const, nsmul_eq_mul]
              · intro y _ hy; exact Finset.sum_eq_zero fun x _ => by simp [hy]
              · intro h; exact False.elim (h (Finset.mem_univ a))
    have hsum_dc : (D : ℝ) * c + (D : ℝ) * c = 1 / (D : ℝ) := by
      dsimp [c]
      field_simp [ne_of_gt hD_pos]
      ring
    unfold choiResDiag choiBorrowed
    linarith
  · unfold choiResDiag
    rw [choiBorrowed_eq_zero_of_defect_ne w R Z sup hsup_w hwab]
    unfold choiBaseDiag
    simp [hwab]

/-- **Zero-Spectral-Theorem Explicit 1-Term + 2-Term Kraus Intertwining Channel Constructor**:
    Given defect grading `w : Fin D → W`, positive diagonal operator `M = diag(m)` constant on
    `w`-fibers, real symmetric matrices `R, Z` satisfying fiberwise diagonal conservation, and
    valid off-diagonal supply pairs `(i(u,v), j(u,v))` with perturbation ratios `≤ 1 / (2 D²)`,
    constructs an explicit finite-Kraus `Φ : CPTPMap D D` sending `R ↦ Z` AND `M R M ↦ M Z M`! -/
theorem intertwining_choi_cptp_of_supply {D : ℕ} {W : Type*} [DecidableEq W]
    (w : Fin D → W) (m : Fin D → ℝ)
    (hw_m : ∀ u v : Fin D, w u = w v → m u = m v)
    (R Z : Matrix (Fin D) (Fin D) ℝ)
    (hR_sym : ∀ i j : Fin D, R i j = R j i)
    (hZ_sym : ∀ u v : Fin D, Z u v = Z v u)
    (hdiag : ∀ a : Fin D, (∑ b : Fin D, choiBaseDiag w a b * R b b) = Z a a)
    (sup : Fin D → Fin D → Fin D × Fin D)
    (hsup_w : ∀ uv ∈ choiOffPairs Z,
      w (sup uv.1 uv.2).1 = w uv.1 ∧ w (sup uv.1 uv.2).2 = w uv.2)
    (hsup_nz : ∀ uv ∈ choiOffPairs Z, R (sup uv.1 uv.2).1 (sup uv.1 uv.2).2 ≠ 0)
    (hbnd : ∀ uv ∈ choiOffPairs Z,
      |Z uv.1 uv.2 / R (sup uv.1 uv.2).1 (sup uv.1 uv.2).2| ≤ 1 / (2 * (D : ℝ) ^ 2)) :
    let diagM : Matrix (Fin D) (Fin D) ℂ := diagonal (fun u => (m u : ℂ))
    ∃ Φ : CPTPMap D D,
      Φ.apply (R.map Complex.ofReal) = Z.map Complex.ofReal ∧
      Φ.apply (diagM * R.map Complex.ofReal * diagM) =
        diagM * Z.map Complex.ofReal * diagM := by
  intro diagM
  have hres_nn : ∀ a b : Fin D, 0 ≤ choiResDiag w R Z sup a b :=
    choiResDiag_nonneg_of_bound w R Z sup hsup_w hbnd
  -- 1-term Kraus family indexed by `Fin D × Fin D`:
  let K₁ : Fin D × Fin D → Matrix (Fin D) (Fin D) ℂ := fun ab =>
    (Real.sqrt (choiResDiag w R Z sup ab.1 ab.2) : ℂ) • matUnit ab.1 ab.2
  -- 2-term Kraus family indexed by `Fin D × Fin D` (nonzero only on `choiOffPairs Z`):
  let K₂ : Fin D × Fin D → Matrix (Fin D) (Fin D) ℂ := fun uv =>
    if uv ∈ choiOffPairs Z then
      let α := choiAlpha R Z sup uv
      let s := choiSign α
      let ij := sup uv.1 uv.2
      (Real.sqrt |α| : ℂ) • (matUnit uv.1 ij.1 + (s : ℂ) • matUnit uv.2 ij.2)
    else 0
  -- Combined Kraus family indexed by `Fin (D * D + D * D)` via `finSumFinEquiv` and `finProdFinEquiv`:
  let K_all : Fin (D * D + D * D) → Matrix (Fin D) (Fin D) ℂ := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl p => K₁ (finProdFinEquiv.symm p)
    | Sum.inr q => K₂ (finProdFinEquiv.symm q)
  -- Step 1: Trace preservation `∑ idx, (K_all idx)ᴴ * (K_all idx) = 1`
  have hK₁_tp : ∀ ab : Fin D × Fin D,
      (K₁ ab)ᴴ * (K₁ ab) = (choiResDiag w R Z sup ab.1 ab.2 : ℂ) • matUnit ab.2 ab.2 := by
    intro ⟨a, b⟩
    simp only [K₁]
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      matUnit_conjTranspose, matUnit_mul_matUnit]
    simp only [↓reduceIte]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (hres_nn a b)
  have hK₂_tp : ∀ uv : Fin D × Fin D,
      (K₂ uv)ᴴ * (K₂ uv) =
      if uv ∈ choiOffPairs Z then
        ((|choiAlpha R Z sup uv| : ℝ) : ℂ) •
          (matUnit (sup uv.1 uv.2).1 (sup uv.1 uv.2).1 +
           matUnit (sup uv.1 uv.2).2 (sup uv.1 uv.2).2)
      else 0 := by
    intro uv
    by_cases huv : uv ∈ choiOffPairs Z
    · have hne_uv : uv.1 ≠ uv.2 := ne_of_lt (Finset.mem_filter.mp huv).2.1
      have hne_vu : uv.2 ≠ uv.1 := Ne.symm hne_uv
      simp only [K₂, huv, ↓reduceIte]
      let α := choiAlpha R Z sup uv
      let s := choiSign α
      let i := (sup uv.1 uv.2).1
      let j := (sup uv.1 uv.2).2
      change ((Real.sqrt |α| : ℂ) • (matUnit uv.1 i + (s : ℂ) • matUnit uv.2 j))ᴴ *
          ((Real.sqrt |α| : ℂ) • (matUnit uv.1 i + (s : ℂ) • matUnit uv.2 j)) =
        ((|α| : ℝ) : ℂ) • (matUnit i i + matUnit j j)
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        matUnit_conjTranspose, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsq : (Real.sqrt |α| : ℂ) * (Real.sqrt |α| : ℂ) = ((|α| : ℝ) : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (abs_nonneg α)
      rw [hsq]
      congr 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        matUnit_mul_matUnit, matUnit_mul_matUnit, matUnit_mul_matUnit, matUnit_mul_matUnit]
      simp only [↓reduceIte, hne_uv, hne_vu, smul_zero, add_zero, zero_add]
      have hs2 : (s : ℂ) * (s : ℂ) = 1 := by
        norm_cast; exact choiSign_mul_self α
      rw [hs2, one_smul]
    · simp only [K₂, huv, ↓reduceIte, conjTranspose_zero, Matrix.zero_mul]
  have hBorrowed_col : ∀ b : Fin D,
      (∑ a : Fin D, choiBorrowed R Z sup a b) =
      (∑ uv ∈ choiOffPairs Z, if (sup uv.1 uv.2).1 = b then |choiAlpha R Z sup uv| else 0) +
      (∑ uv ∈ choiOffPairs Z, if (sup uv.1 uv.2).2 = b then |choiAlpha R Z sup uv| else 0) := by
    intro b
    unfold choiBorrowed
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single uv.1]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact False.elim (h (Finset.mem_univ uv.1))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single uv.2]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact False.elim (h (Finset.mem_univ uv.2))
  have hTP : (∑ idx : Fin (D * D + D * D), (K_all idx)ᴴ * (K_all idx)) = 1 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [K_all, Equiv.symm_apply_apply]
    rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    simp_rw [hK₁_tp, hK₂_tp]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsum1 : (∑ ab : Fin D × Fin D, (choiResDiag w R Z sup ab.1 ab.2 : ℂ) • matUnit ab.2 ab.2) =
        ∑ b : Fin D, ((∑ a : Fin D, choiResDiag w R Z sup a b : ℝ) : ℂ) • matUnit b b := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
    have hsum2 : (∑ uv ∈ choiOffPairs Z,
        ((|choiAlpha R Z sup uv| : ℝ) : ℂ) •
          (matUnit (sup uv.1 uv.2).1 (sup uv.1 uv.2).1 +
           matUnit (sup uv.1 uv.2).2 (sup uv.1 uv.2).2)) =
        ∑ b : Fin D, ((∑ a : Fin D, choiBorrowed R Z sup a b : ℝ) : ℂ) • matUnit b b := by
      simp_rw [hBorrowed_col, smul_add, Finset.sum_add_distrib, Complex.ofReal_add, add_smul,
        Finset.sum_add_distrib]
      congr 1
      · trans (∑ uv ∈ choiOffPairs Z, ∑ b : Fin D,
            ((if (sup uv.1 uv.2).1 = b then |choiAlpha R Z sup uv| else 0 : ℝ) : ℂ) • matUnit b b)
        · refine Finset.sum_congr rfl fun uv _ => ?_
          rw [Finset.sum_eq_single (sup uv.1 uv.2).1]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_sum, Finset.sum_smul]
      · trans (∑ uv ∈ choiOffPairs Z, ∑ b : Fin D,
            ((if (sup uv.1 uv.2).2 = b then |choiAlpha R Z sup uv| else 0 : ℝ) : ℂ) • matUnit b b)
        · refine Finset.sum_congr rfl fun uv _ => ?_
          rw [Finset.sum_eq_single (sup uv.1 uv.2).2]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_sum, Finset.sum_smul]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcancel : ∀ b : Fin D,
        ((∑ a : Fin D, choiResDiag w R Z sup a b : ℝ) : ℂ) • matUnit b b +
        ((∑ a : Fin D, choiBorrowed R Z sup a b : ℝ) : ℂ) • matUnit b b = matUnit b b := by
      intro b
      rw [← add_smul]
      have hrb : (∑ a : Fin D, choiResDiag w R Z sup a b) +
          (∑ a : Fin D, choiBorrowed R Z sup a b) = 1 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ a : Fin D, choiResDiag w R Z sup a b + choiBorrowed R Z sup a b =
            choiBaseDiag w a b := fun a => sub_add_cancel _ _
        simp_rw [hpt]
        exact sum_choiBaseDiag_col w b
      have hrbC : ((∑ a : Fin D, choiResDiag w R Z sup a b : ℝ) : ℂ) +
          ((∑ a : Fin D, choiBorrowed R Z sup a b : ℝ) : ℂ) = 1 := by
        norm_cast
      rw [hrbC, one_smul]
    simp_rw [hcancel, sum_matUnit_diag]
  let Φ : CPTPMap D D :=
    { r := D * D + D * D
      K := K_all
      trace_preserving := hTP }
  -- Step 2: Every Kraus operator commutes with `diagM = diagonal (fun u => (m u : ℂ))`!
  have hUnit_intertwine : ∀ a b : Fin D, m a = m b →
      diagM * matUnit a b = matUnit a b * diagM := by
    intro a b hmab
    ext r c
    dsimp [diagM]
    rw [diagonal_mul, mul_diagonal]
    simp only [matUnit_apply]
    by_cases h : r = a ∧ c = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hmab, mul_comm]
    · simp [h]
  have hK_intertwine : ∀ idx : Fin Φ.r, diagM * Φ.K idx = Φ.K idx * diagM := by
    intro idx
    change diagM * K_all idx = K_all idx * diagM
    dsimp [K_all]
    cases hsum : finSumFinEquiv.symm idx with
    | inl p =>
      let ab := finProdFinEquiv.symm p
      change diagM * K₁ ab = K₁ ab * diagM
      by_cases hw : w ab.1 = w ab.2
      · dsimp [K₁]
        rw [Matrix.mul_smul, Matrix.smul_mul, hUnit_intertwine ab.1 ab.2 (hw_m _ _ hw)]
      · have hz : choiResDiag w R Z sup ab.1 ab.2 = 0 := by
          unfold choiResDiag
          rw [choiBorrowed_eq_zero_of_defect_ne w R Z sup hsup_w hw]
          unfold choiBaseDiag; simp [hw]
        dsimp [K₁]; rw [hz, Real.sqrt_zero]; simp
    | inr q =>
      let uv := finProdFinEquiv.symm q
      change diagM * K₂ uv = K₂ uv * diagM
      by_cases huv : uv ∈ choiOffPairs Z
      · obtain ⟨hw1, hw2⟩ := hsup_w uv huv
        dsimp [K₂]
        simp only [huv, ↓reduceIte]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul,
          hUnit_intertwine uv.1 (sup uv.1 uv.2).1 (hw_m _ _ hw1.symm),
          hUnit_intertwine uv.2 (sup uv.1 uv.2).2 (hw_m _ _ hw2.symm)]
      · dsimp [K₂]; simp [huv]
  -- Step 3: Exact action `Φ.apply (R.map ofReal) = Z.map ofReal`!
  let R_C := R.map Complex.ofReal
  let Z_C := Z.map Complex.ofReal
  have hK₁_act : ∀ ab : Fin D × Fin D,
      (K₁ ab) * R_C * (K₁ ab)ᴴ =
      ((choiResDiag w R Z sup ab.1 ab.2 * R ab.2 ab.2 : ℝ) : ℂ) • matUnit ab.1 ab.1 := by
    intro ⟨a, b⟩
    simp only [K₁]
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, matUnit_conjTranspose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      matUnit_sandwich, smul_smul]
    have hRbb : R_C b b = (R b b : ℂ) := rfl
    rw [hRbb]
    congr 1
    have hsq : Real.sqrt (choiResDiag w R Z sup a b) * Real.sqrt (choiResDiag w R Z sup a b) =
        choiResDiag w R Z sup a b := Real.mul_self_sqrt (hres_nn a b)
    push_cast
    calc
      (Real.sqrt (choiResDiag w R Z sup a b) : ℂ) *
          (Real.sqrt (choiResDiag w R Z sup a b) : ℂ) * (R b b : ℂ)
          = ((Real.sqrt (choiResDiag w R Z sup a b) *
              Real.sqrt (choiResDiag w R Z sup a b) : ℝ) : ℂ) * (R b b : ℂ) := by push_cast; ring
      _ = (choiResDiag w R Z sup a b : ℂ) * (R b b : ℂ) := by rw [hsq]
  have hK₂_act : ∀ uv : Fin D × Fin D,
      (K₂ uv) * R_C * (K₂ uv)ᴴ =
      if uv ∈ choiOffPairs Z then
        ((|choiAlpha R Z sup uv| * R (sup uv.1 uv.2).1 (sup uv.1 uv.2).1 : ℝ) : ℂ) •
          matUnit uv.1 uv.1 +
        ((|choiAlpha R Z sup uv| * R (sup uv.1 uv.2).2 (sup uv.1 uv.2).2 : ℝ) : ℂ) •
          matUnit uv.2 uv.2 +
        (Z uv.1 uv.2 : ℂ) • matUnit uv.1 uv.2 +
        (Z uv.2 uv.1 : ℂ) • matUnit uv.2 uv.1
      else 0 := by
    intro uv
    by_cases huv : uv ∈ choiOffPairs Z
    · simp only [K₂, huv, ↓reduceIte]
      let α := choiAlpha R Z sup uv
      let s := choiSign α
      let i := (sup uv.1 uv.2).1
      let j := (sup uv.1 uv.2).2
      change ((Real.sqrt |α| : ℂ) • (matUnit uv.1 i + (s : ℂ) • matUnit uv.2 j)) * R_C *
          ((Real.sqrt |α| : ℂ) • (matUnit uv.1 i + (s : ℂ) • matUnit uv.2 j))ᴴ =
        ((|α| * R i i : ℝ) : ℂ) • matUnit uv.1 uv.1 +
        ((|α| * R j j : ℝ) : ℂ) • matUnit uv.2 uv.2 +
        (Z uv.1 uv.2 : ℂ) • matUnit uv.1 uv.2 +
        (Z uv.2 uv.1 : ℂ) • matUnit uv.2 uv.1
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        matUnit_conjTranspose, matUnit_conjTranspose,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsq : (Real.sqrt |α| : ℂ) * (Real.sqrt |α| : ℂ) = ((|α| : ℝ) : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (abs_nonneg α)
      rw [hsq]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul,
        matUnit_sandwich, matUnit_sandwich, matUnit_sandwich, matUnit_sandwich]
      have hR_entry : ∀ a b : Fin D, R_C a b = (R a b : ℂ) := fun _ _ => rfl
      rw [hR_entry, hR_entry, hR_entry, hR_entry]
      simp only [smul_add, smul_smul]
      have hα_mul : |α| * (s * R i j) = Z uv.1 uv.2 := by
        calc
          |α| * (s * R i j) = (|α| * s) * R i j := by ring
          _ = α * R i j := by rw [abs_mul_choiSign]
          _ = (Z uv.1 uv.2 / R i j) * R i j := by
                dsimp [α, choiAlpha, i, j]; simp [huv]
          _ = Z uv.1 uv.2 := div_mul_cancel₀ _ (hsup_nz uv huv)
      have hα_mul_sym : |α| * (s * R j i) = Z uv.2 uv.1 := by
        rw [hR_sym j i, hZ_sym uv.2 uv.1]
        exact hα_mul
      have hc1 : ((|α| : ℝ) : ℂ) * (R i i : ℂ) = ((|α| * R i i : ℝ) : ℂ) := by push_cast; ring
      have hc2 : ((|α| : ℝ) : ℂ) * ((s : ℂ) * (R i j : ℂ)) = (Z uv.1 uv.2 : ℂ) := by
        rw [← hα_mul]; push_cast; ring
      have hc3 : ((|α| : ℝ) : ℂ) * ((s : ℂ) * (R j i : ℂ)) = (Z uv.2 uv.1 : ℂ) := by
        rw [← hα_mul_sym]; push_cast; ring
      have hc4 : ((|α| : ℝ) : ℂ) * (((s : ℂ) * (s : ℂ)) * (R j j : ℂ)) = ((|α| * R j j : ℝ) : ℂ) := by
        have hs2C : (s : ℂ) * (s : ℂ) = 1 := by norm_cast; exact choiSign_mul_self α
        rw [hs2C, one_mul]; push_cast; ring
      rw [hc1, hc2, hc3, hc4]
      abel
    · simp only [K₂, huv, ↓reduceIte, Matrix.zero_mul]
  have hBorrowed_row : ∀ a : Fin D,
      (∑ b : Fin D, choiBorrowed R Z sup a b * R b b) =
      (∑ uv ∈ choiOffPairs Z,
        if uv.1 = a then |choiAlpha R Z sup uv| * R (sup uv.1 uv.2).1 (sup uv.1 uv.2).1 else 0) +
      (∑ uv ∈ choiOffPairs Z,
        if uv.2 = a then |choiAlpha R Z sup uv| * R (sup uv.1 uv.2).2 (sup uv.1 uv.2).2 else 0) := by
    intro a
    unfold choiBorrowed
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single (sup uv.1 uv.2).1]
      · by_cases h : uv.1 = a <;> simp [h]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single (sup uv.1 uv.2).2]
      · by_cases h : uv.2 = a <;> simp [h]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hAct_R : Φ.apply R_C = Z_C := by
    change (∑ idx : Fin (D * D + D * D), K_all idx * R_C * (K_all idx)ᴴ) = Z_C
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [K_all, Equiv.symm_apply_apply]
    rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    simp_rw [hK₁_act, hK₂_act]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    ext r c
    have hZc : Z_C r c = (Z r c : ℂ) := rfl
    rw [hZc]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, matUnit_apply, smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc
      have h1 : (∑ ab : Fin D × Fin D,
          ((choiResDiag w R Z sup ab.1 ab.2 * R ab.2 ab.2 : ℝ) : ℂ) *
            (if r = ab.1 ∧ r = ab.1 then (1 : ℂ) else 0)) =
          ((∑ b : Fin D, choiResDiag w R Z sup r b * R b b : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
        · simp [Complex.ofReal_sum]
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
        · intro h; exact False.elim (h (Finset.mem_univ r))
      have h2 : (∑ uv ∈ choiOffPairs Z,
          (((|choiAlpha R Z sup uv| * R (sup uv.1 uv.2).1 (sup uv.1 uv.2).1 : ℝ) : ℂ) *
              (if r = uv.1 ∧ r = uv.1 then (1 : ℂ) else 0) +
            ((|choiAlpha R Z sup uv| * R (sup uv.1 uv.2).2 (sup uv.1 uv.2).2 : ℝ) : ℂ) *
              (if r = uv.2 ∧ r = uv.2 then (1 : ℂ) else 0) +
            (Z uv.1 uv.2 : ℂ) * (if r = uv.1 ∧ r = uv.2 then (1 : ℂ) else 0) +
            (Z uv.2 uv.1 : ℂ) * (if r = uv.2 ∧ r = uv.1 then (1 : ℂ) else 0))) =
          ((∑ b : Fin D, choiBorrowed R Z sup r b * R b b : ℝ) : ℂ) := by
        rw [hBorrowed_row r, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun uv huv => ?_
        have hne : uv.1 ≠ uv.2 := ne_of_lt (Finset.mem_filter.mp huv).2.1
        have hno1 : ¬(r = uv.1 ∧ r = uv.2) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
        have hno2 : ¬(r = uv.2 ∧ r = uv.1) := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
        simp only [hno1, hno2, ↓reduceIte, mul_zero, add_zero]
        have hA1 : (r = uv.1 ∧ r = uv.1) ↔ uv.1 = r :=
          ⟨fun h => h.1.symm, fun h => ⟨h.symm, h.symm⟩⟩
        have hA2 : (r = uv.2 ∧ r = uv.2) ↔ uv.2 = r :=
          ⟨fun h => h.1.symm, fun h => ⟨h.symm, h.symm⟩⟩
        simp only [hA1, hA2]
        by_cases hr1 : uv.1 = r <;> by_cases hr2 : uv.2 = r <;> simp [hr1, hr2]
      rw [h1, h2]
      norm_cast
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ b : Fin D,
          choiResDiag w R Z sup r b * R b b + choiBorrowed R Z sup r b * R b b =
          choiBaseDiag w r b * R b b := fun b => by
        rw [← add_mul, choiResDiag, sub_add_cancel]
      simp_rw [hpt]
      exact hdiag r
    · have h1 : (∑ ab : Fin D × Fin D,
          ((choiResDiag w R Z sup ab.1 ab.2 * R ab.2 ab.2 : ℝ) : ℂ) *
            (if r = ab.1 ∧ c = ab.1 then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun ab _ => ?_
        have hno : ¬(r = ab.1 ∧ c = ab.1) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
        simp [hno]
      rw [h1, zero_add]
      have hdiag_drop : ∀ uv ∈ choiOffPairs Z,
          (((|choiAlpha R Z sup uv| * R (sup uv.1 uv.2).1 (sup uv.1 uv.2).1 : ℝ) : ℂ) *
              (if r = uv.1 ∧ c = uv.1 then (1 : ℂ) else 0) +
            ((|choiAlpha R Z sup uv| * R (sup uv.1 uv.2).2 (sup uv.1 uv.2).2 : ℝ) : ℂ) *
              (if r = uv.2 ∧ c = uv.2 then (1 : ℂ) else 0) +
            (Z uv.1 uv.2 : ℂ) * (if r = uv.1 ∧ c = uv.2 then (1 : ℂ) else 0) +
            (Z uv.2 uv.1 : ℂ) * (if r = uv.2 ∧ c = uv.1 then (1 : ℂ) else 0)) =
          (Z uv.1 uv.2 : ℂ) * (if r = uv.1 ∧ c = uv.2 then (1 : ℂ) else 0) +
          (Z uv.2 uv.1 : ℂ) * (if r = uv.2 ∧ c = uv.1 then (1 : ℂ) else 0) := by
        intro uv _
        have hno1 : ¬(r = uv.1 ∧ c = uv.1) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
        have hno2 : ¬(r = uv.2 ∧ c = uv.2) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
        simp [hno1, hno2]
      rw [Finset.sum_congr rfl hdiag_drop]
      rcases lt_trichotomy r c with hlt | heq | hgt
      · by_cases hZ : Z r c = 0
        · rw [hZ, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun uv huv => ?_
          have huv_lt : uv.1 < uv.2 := (Finset.mem_filter.mp huv).2.1
          have huv_nz : Z uv.1 uv.2 ≠ 0 := (Finset.mem_filter.mp huv).2.2
          have hno1 : ¬(r = uv.1 ∧ c = uv.2) := by
            rintro ⟨rfl, rfl⟩; exact huv_nz hZ
          have hno2 : ¬(r = uv.2 ∧ c = uv.1) := by
            rintro ⟨rfl, rfl⟩; exact lt_asymm hlt huv_lt
          simp [hno1, hno2]
        · have hmem : (r, c) ∈ choiOffPairs Z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hZ⟩
          rw [Finset.sum_eq_single (r, c)]
          · have hno2 : ¬(r = c ∧ c = r) := fun h => hrc h.1
            simp [hno2]
          · intro uv huv hne_pair
            have huv_lt : uv.1 < uv.2 := (Finset.mem_filter.mp huv).2.1
            have hno1 : ¬(r = uv.1 ∧ c = uv.2) := by
              rintro ⟨h1, h2⟩; exact hne_pair (Prod.ext h1.symm h2.symm)
            have hno2 : ¬(r = uv.2 ∧ c = uv.1) := by
              rintro ⟨rfl, rfl⟩; exact lt_asymm hlt huv_lt
            simp [hno1, hno2]
          · intro hm; exact False.elim (hm hmem)
      · exact False.elim (hrc heq)
      · by_cases hZ : Z c r = 0
        · have hZrc : Z r c = 0 := by rw [hZ_sym r c, hZ]
          rw [hZrc, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun uv huv => ?_
          have huv_lt : uv.1 < uv.2 := (Finset.mem_filter.mp huv).2.1
          have huv_nz : Z uv.1 uv.2 ≠ 0 := (Finset.mem_filter.mp huv).2.2
          have hno1 : ¬(r = uv.1 ∧ c = uv.2) := by
            rintro ⟨rfl, rfl⟩; exact lt_asymm hgt huv_lt
          have hno2 : ¬(r = uv.2 ∧ c = uv.1) := by
            rintro ⟨rfl, rfl⟩; exact huv_nz hZ
          simp [hno1, hno2]
        · have hmem : (c, r) ∈ choiOffPairs Z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hZ⟩
          rw [Finset.sum_eq_single (c, r)]
          · have hno1 : ¬(r = c ∧ c = r) := fun h => hrc h.1
            simp [hno1]
          · intro uv huv hne_pair
            have huv_lt : uv.1 < uv.2 := (Finset.mem_filter.mp huv).2.1
            have hno1 : ¬(r = uv.1 ∧ c = uv.2) := by
              rintro ⟨rfl, rfl⟩; exact lt_asymm hgt huv_lt
            have hno2 : ¬(r = uv.2 ∧ c = uv.1) := by
              rintro ⟨h1, h2⟩; exact hne_pair (Prod.ext h2.symm h1.symm)
            simp [hno1, hno2]
          · intro hm; exact False.elim (hm hmem)
  -- Step 4: Intertwining automatically delivers `Φ.apply (diagM * R_C * diagM) = diagM * Z_C * diagM`!
  have hMH : diagM.IsHermitian := isHermitian_diagonal_real m
  have hK_star_intertwine : ∀ idx : Fin Φ.r, (Φ.K idx)ᴴ * diagM = diagM * (Φ.K idx)ᴴ := by
    intro idx
    have h := congrArg conjTranspose (hK_intertwine idx)
    simp only [conjTranspose_mul, hMH.eq] at h
    exact h
  have hAct_MRM : Φ.apply (diagM * R_C * diagM) = diagM * Z_C * diagM := by
    rw [← hAct_R]
    unfold CPTPMap.apply
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    calc
      Φ.K idx * (diagM * R_C * diagM) * (Φ.K idx)ᴴ
          = (Φ.K idx * diagM) * R_C * (diagM * (Φ.K idx)ᴴ) := by simp [Matrix.mul_assoc]
      _ = (diagM * Φ.K idx) * R_C * ((Φ.K idx)ᴴ * diagM) := by
            rw [← hK_intertwine idx, ← hK_star_intertwine idx]
      _ = diagM * (Φ.K idx * R_C * (Φ.K idx)ᴴ) * diagM := by simp [Matrix.mul_assoc]
  exact ⟨Φ, hAct_R, hAct_MRM⟩

/-- Pointwise-quantified wrapper around `intertwining_choi_cptp_of_supply` avoiding any concrete
    `Finset.univ` unfolding on `Fin D × Fin D`. -/
theorem intertwining_choi_cptp_of_pointwise_supply {D : ℕ} {W : Type*} [DecidableEq W]
    (w : Fin D → W) (m : Fin D → ℝ)
    (hw_m : ∀ u v : Fin D, w u = w v → m u = m v)
    (R Z : Matrix (Fin D) (Fin D) ℝ)
    (hR_sym : ∀ i j : Fin D, R i j = R j i)
    (hZ_sym : ∀ u v : Fin D, Z u v = Z v u)
    (hdiag : ∀ a : Fin D, (∑ b : Fin D, choiBaseDiag w a b * R b b) = Z a a)
    (sup : Fin D → Fin D → Fin D × Fin D)
    (hsup_w : ∀ u v : Fin D, u < v → Z u v ≠ 0 →
      w (sup u v).1 = w u ∧ w (sup u v).2 = w v)
    (hsup_nz : ∀ u v : Fin D, u < v → Z u v ≠ 0 → R (sup u v).1 (sup u v).2 ≠ 0)
    (hbnd : ∀ u v : Fin D, u < v → Z u v ≠ 0 →
      |Z u v / R (sup u v).1 (sup u v).2| ≤ 1 / (2 * (D : ℝ) ^ 2)) :
    let diagM : Matrix (Fin D) (Fin D) ℂ := diagonal (fun u => (m u : ℂ))
    ∃ Φ : CPTPMap D D,
      Φ.apply (R.map Complex.ofReal) = Z.map Complex.ofReal ∧
      Φ.apply (diagM * R.map Complex.ofReal * diagM) =
        diagM * Z.map Complex.ofReal * diagM := by
  refine intertwining_choi_cptp_of_supply w m hw_m R Z hR_sym hZ_sym hdiag sup
    (fun uv huv => ?_) (fun uv huv => ?_) (fun uv huv => ?_)
  · have h := (Finset.mem_filter.mp huv).2
    exact hsup_w uv.1 uv.2 h.1 h.2
  · have h := (Finset.mem_filter.mp huv).2
    exact hsup_nz uv.1 uv.2 h.1 h.2
  · have h := (Finset.mem_filter.mp huv).2
    exact hbnd uv.1 uv.2 h.1 h.2

/-! ## 5. Two-Step Non-Orthogonal Catalyst Support Compression (`support compression`) -/

lemma IsPSD.mulVec_zero_of_vecQuad_zero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : IsPSD B) {x : Fin d → ℂ} (hx : (vecQuad B x).re = 0) :
    B *ᵥ x = 0 := by
  by_contra hne
  let y := B *ᵥ x
  have hy_pos : 0 < ∑ i : Fin d, Complex.normSq (y i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (y i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hpoly : ∀ t : ℝ,
      0 ≤ 2 * t * (∑ i : Fin d, Complex.normSq (y i)) + t ^ 2 * (vecQuad B y).re := by
    intro t
    have hq := hB.2 (x + (t : ℂ) • y)
    have hexp : (vecQuad B (x + (t : ℂ) • y)).re =
        (vecQuad B x).re + 2 * t * (∑ i : Fin d, Complex.normSq (y i)) +
        t ^ 2 * (vecQuad B y).re := by
      have h1 : vecQuad B (x + (t : ℂ) • y) =
          vecQuad B x + (t : ℂ) * (star x ⬝ᵥ (B *ᵥ y) + star y ⬝ᵥ y) +
          ((t ^ 2 : ℝ) : ℂ) * vecQuad B y := by
        simp only [vecQuad, mulVec_add, mulVec_smul, star_add, star_smul,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
        change _ = _ + (t : ℂ) * (star x ⬝ᵥ (B *ᵥ y) + star y ⬝ᵥ (B *ᵥ x)) + _
        push_cast; ring
      have hxy : star x ⬝ᵥ (B *ᵥ y) = star y ⬝ᵥ y := by
        have hstar : star x ᵥ* B = star (Bᴴ *ᵥ x) := by
          ext j
          simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
            star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [dotProduct_mulVec, hstar, hB.1.eq]
      have hyy : (star y ⬝ᵥ y).re = ∑ i : Fin d, Complex.normSq (y i) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [h1, hxy]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hyy]
      ring
    linarith [hq, hexp, hx]
  have hBy_nn : 0 ≤ (vecQuad B y).re := hB.2 y
  by_cases hBy0 : (vecQuad B y).re = 0
  · have h1 := hpoly (-1); rw [hBy0] at h1; linarith
  · have hBy_pos : 0 < (vecQuad B y).re := lt_of_le_of_ne hBy_nn (Ne.symm hBy0)
    let t₀ := -(∑ i : Fin d, Complex.normSq (y i)) / (vecQuad B y).re
    have h1 := hpoly t₀
    have hs : 2 * t₀ * (∑ i : Fin d, Complex.normSq (y i)) + t₀ ^ 2 * (vecQuad B y).re =
        -((∑ i : Fin d, Complex.normSq (y i)) ^ 2 / (vecQuad B y).re) := by
      dsimp [t₀]; field_simp [ne_of_gt hBy_pos]; ring
    rw [hs] at h1
    have hpos : 0 < (∑ i : Fin d, Complex.normSq (y i)) ^ 2 / (vecQuad B y).re :=
      div_pos (sq_pos_of_pos hy_pos) hBy_pos
    linarith

lemma IsPSD.entry_zero_of_diag_re_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) {j : Fin d} (hj : (A j j).re = 0) (k : Fin d) :
    A k j = 0 ∧ A j k = 0 := by
  have hcol : A *ᵥ Pi.single j 1 = 0 := by
    apply hA.mulVec_zero_of_vecQuad_zero
    rwa [vecQuad_stdBasis]
  have hkj : A k j = 0 := by
    have h1 := congrFun hcol k
    simpa [mulVec_single_one] using h1
  have hjk : A j k = 0 := by
    have h2 := congrFun (congrFun hA.1.eq j) k
    simp only [conjTranspose_apply, hkj, star_zero] at h2
    exact h2.symm
  exact ⟨hkj, hjk⟩

/-- Unitary basis rotation `K^U_l = Uᴴ * K_l * U` on the catalyst Hilbert space. -/
def rotateCatalyst {h d_c : ℕ} (K : Experiment h d_c)
    (U : Matrix (Fin d_c) (Fin d_c) ℂ) : Experiment h d_c :=
  fun l => Uᴴ * K l * U

lemma rotateCatalyst_convertible {h d₁ d₂ d_c : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} {K : Experiment h d_c}
    {U : Matrix (Fin d_c) (Fin d_c) ℂ} (hU_star : Uᴴ * U = 1) (hU_mul : U * Uᴴ = 1)
    (hconv : ExactConvertible (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ExactConvertible (X ⊗ₑ rotateCatalyst K U) (Y ⊗ₑ rotateCatalyst K U) := by
  rcases hconv with ⟨Φ, hΦ⟩
  let Φ_in : CPTPMap (d₁ * d_c) (d₁ * d_c) :=
    { r := 1
      K := fun _ => (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ U
      trace_preserving := by
        rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
          matTensor_mul, Matrix.mul_one, hU_star, matTensor_one] }
  let Φ_out : CPTPMap (d₂ * d_c) (d₂ * d_c) :=
    { r := 1
      K := fun _ => (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ Uᴴ
      trace_preserving := by
        rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
          conjTranspose_conjTranspose, matTensor_mul, Matrix.mul_one, hU_mul, matTensor_one] }
  refine ⟨Φ_out.comp (Φ.comp Φ_in), fun l => ?_⟩
  dsimp only [expTensor] at hΦ ⊢
  rw [CPTPMap.comp_apply, CPTPMap.comp_apply]
  have hin : Φ_in.apply (X l ⊗ₘ rotateCatalyst K U l) = X l ⊗ₘ K l := by
    change ∑ _ : Fin 1,
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ U) * (X l ⊗ₘ (Uᴴ * K l * U)) *
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ U)ᴴ = X l ⊗ₘ K l
    rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
      matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    calc
      U * (Uᴴ * K l * U) * Uᴴ = (U * Uᴴ) * K l * (U * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = K l := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hin, hΦ l]
  change ∑ _ : Fin 1,
      ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ Uᴴ) * (Y l ⊗ₘ K l) *
        ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ Uᴴ)ᴴ = Y l ⊗ₘ (Uᴴ * K l * U)
  rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
    conjTranspose_conjTranspose, matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.mul_one]

/-- Canonical equivalence `Fin S.card ≃ {j : Fin d_c // j ∈ S}`. -/
def coordEquiv {d_c : ℕ} (S : Finset (Fin d_c)) : Fin S.card ≃ {j : Fin d_c // j ∈ S} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

/-- Coordinate isometric embedding `W : Matrix (Fin d_c) (Fin S.card) ℂ` onto `S ⊆ Fin d_c`. -/
def coordEmbed {d_c : ℕ} (S : Finset (Fin d_c)) : Matrix (Fin d_c) (Fin S.card) ℂ :=
  Matrix.of fun j a => if j = (coordEquiv S a).1 then 1 else 0

/-- Diagonal coordinate projection `P = diag(1_{j ∈ S})` onto `S ⊆ Fin d_c`. -/
def coordProj {d_c : ℕ} (S : Finset (Fin d_c)) : Matrix (Fin d_c) (Fin d_c) ℂ :=
  diagonal (fun j => if j ∈ S then 1 else 0)

lemma coordEmbed_conjTranspose_mul {d_c : ℕ} (S : Finset (Fin d_c)) :
    (coordEmbed S)ᴴ * coordEmbed S = 1 := by
  ext a b
  simp only [coordEmbed, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (coordEquiv S a).1]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : (coordEquiv S a).1 ≠ (coordEquiv S b).1 :=
        fun h => hab ((coordEquiv S).injective (Subtype.ext h))
      simp [hab, hne]
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma coordEmbed_mul_conjTranspose {d_c : ℕ} (S : Finset (Fin d_c)) :
    coordEmbed S * (coordEmbed S)ᴴ = coordProj S := by
  ext i j
  simp only [coordEmbed, coordProj, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single ((coordEquiv S).symm ⟨i, hi⟩)]
      · simp [hi]
      · intro a _ ha
        have hne : i ≠ (coordEquiv S a).1 :=
          fun h => ha ((coordEquiv S).symm_apply_eq.mpr (Subtype.ext h)).symm
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : i ≠ (coordEquiv S a).1 := fun h => hi (h ▸ (coordEquiv S a).2)
      simp [hne]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hia : i = (coordEquiv S a).1
    · have hja : j ≠ (coordEquiv S a).1 := fun h => hij (hia.trans h.symm)
      simp [hia, hja]
    · simp [hia]

lemma coordProj_props {d_c : ℕ} (S : Finset (Fin d_c)) :
    (coordProj S).IsHermitian ∧
    coordProj S * coordProj S = coordProj S ∧
    (1 - coordProj S).IsHermitian ∧
    (1 - coordProj S) * (1 - coordProj S) = 1 - coordProj S ∧
    IsPSD (coordProj S) ∧
    IsPSD (1 - coordProj S) := by
  let fP : Fin d_c → ℝ := fun j => if j ∈ S then 1 else 0
  let f1P : Fin d_c → ℝ := fun j => if j ∈ S then 0 else 1
  have hP_real : coordProj S = diagonal (fun j : Fin d_c => (fP j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [coordProj, fP, hi]
    · simp [coordProj, diagonal_apply_ne _ hij]
  have h1P_real : 1 - coordProj S = diagonal (fun j : Fin d_c => (f1P j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [coordProj, f1P, hi]
    · simp [coordProj, Matrix.one_apply_ne hij, diagonal_apply_ne _ hij]
  have hPP : coordProj S * coordProj S = coordProj S := by
    unfold coordProj
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [hi]
    · simp [diagonal_apply_ne _ hij]
  have h1P2 : (1 - coordProj S) * (1 - coordProj S) = 1 - coordProj S := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPP]
    abel
  have hPSD_P : IsPSD (coordProj S) := by
    rw [hP_real]
    exact isPSD_diagonal_real (fun j => by dsimp [fP]; split_ifs <;> norm_num)
  have hPSD_1P : IsPSD (1 - coordProj S) := by
    rw [h1P_real]
    exact isPSD_diagonal_real (fun j => by dsimp [f1P]; split_ifs <;> norm_num)
  exact ⟨hPSD_P.1, hPP, hPSD_1P.1, h1P2, hPSD_P, hPSD_1P⟩

lemma isPD_coordEmbed_compress {d_c : ℕ} (S : Finset (Fin d_c))
    {A : Matrix (Fin d_c) (Fin d_c) ℂ} (hA : IsPD A) :
    IsPD ((coordEmbed S)ᴴ * A * coordEmbed S) := by
  let W := coordEmbed S
  have hWW : Wᴴ * W = 1 := coordEmbed_conjTranspose_mul S
  have h1 : Wᴴ * A * W = Wᴴ * A * (Wᴴ)ᴴ := by simp
  refine ⟨by rw [h1]; exact (hA.isPSD.conj Wᴴ).1, fun v hv => ?_⟩
  rw [h1, vecQuad_conj, conjTranspose_conjTranspose]
  apply hA.2 (W *ᵥ v)
  intro hz
  apply hv
  calc
    v = (1 : Matrix (Fin S.card) (Fin S.card) ℂ) *ᵥ v := (one_mulVec v).symm
    _ = (Wᴴ * W) *ᵥ v := by rw [hWW]
    _ = Wᴴ *ᵥ (W *ᵥ v) := (mulVec_mulVec v Wᴴ W).symm
    _ = 0 := by rw [hz, mulVec_zero]

lemma isPD_coordEmbed_compress_pos_diag {d_c : ℕ} {μ : Fin d_c → ℝ}
    (S : Finset (Fin d_c)) (hS : ∀ j ∈ S, 0 < μ j) :
    IsPD ((coordEmbed S)ᴴ * diagonal (fun j => (μ j : ℂ)) * coordEmbed S) := by
  have heq : (coordEmbed S)ᴴ * diagonal (fun j => (μ j : ℂ)) * coordEmbed S =
      diagonal (fun a => (μ (coordEquiv S a).1 : ℂ)) := by
    ext a b
    simp only [coordEmbed, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diagonal_apply]
    rw [Finset.sum_eq_single (coordEquiv S b).1]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (coordEquiv S b).1]
      · by_cases hab : a = b
        · subst hab; simp
        · have hne : (coordEquiv S b).1 ≠ (coordEquiv S a).1 :=
            fun h => hab ((coordEquiv S).injective (Subtype.ext h.symm))
          simp [hab, hne]
      · intro x _ hx; simp [hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro y _ hy; simp [hy]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [heq]
  exact isPD_diagonal_real (fun a => hS (coordEquiv S a).1 (coordEquiv S a).2)

lemma psd_supported_on_coordProj {d_c : ℕ} (S : Finset (Fin d_c))
    {A : Matrix (Fin d_c) (Fin d_c) ℂ} (hA : IsPSD A)
    (hzero : ∀ j : Fin d_c, j ∉ S → (A j j).re = 0) :
    coordProj S * A = A ∧ A * coordProj S = A ∧
    coordEmbed S * ((coordEmbed S)ᴴ * A * coordEmbed S) * (coordEmbed S)ᴴ = A := by
  have hL : coordProj S * A = A := by
    ext i k
    unfold coordProj
    rw [diagonal_mul]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [(hA.entry_zero_of_diag_re_zero (hzero i hi) k).2, hi]
  have hR : A * coordProj S = A := by
    ext k j
    unfold coordProj
    rw [mul_diagonal]
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [(hA.entry_zero_of_diag_re_zero (hzero j hj) k).1, hj]
  have hW : coordEmbed S * ((coordEmbed S)ᴴ * A * coordEmbed S) * (coordEmbed S)ᴴ = A := by
    calc
      coordEmbed S * ((coordEmbed S)ᴴ * A * coordEmbed S) * (coordEmbed S)ᴴ
          = (coordEmbed S * (coordEmbed S)ᴴ) * A * (coordEmbed S * (coordEmbed S)ᴴ) := by
            simp [Matrix.mul_assoc]
      _ = coordProj S * A * coordProj S := by rw [coordEmbed_mul_conjTranspose]
      _ = A := by rw [hL, hR]
  exact ⟨hL, hR, hW⟩

lemma isPSD_sub_proj_of_comm {n : ℕ} {B Q : Matrix (Fin n) (Fin n) ℂ}
    (hB : IsPSD B) (hQH : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hBQ : B * Q = Q) (hQB : Q * B = Q) :
    B - Q = (1 - Q) * B * (1 - Q) ∧ IsPSD (B - Q) := by
  have hfact : B - Q = (1 - Q) * B * (1 - Q) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hQB, hBQ, hQ2]
    abel
  have h1Q_H : (1 - Q)ᴴ = 1 - Q := by
    rw [conjTranspose_sub, conjTranspose_one, hQH.eq]
  refine ⟨hfact, ⟨?_, fun v => ?_⟩⟩
  · rw [IsHermitian, conjTranspose_sub, hB.1.eq, hQH.eq]
  · have hq : (1 - Q) * B * (1 - Q) = (1 - Q) * B * (1 - Q)ᴴ := by rw [h1Q_H]
    rw [hfact, hq, vecQuad_conj]
    exact hB.2 _

/-- Key invariant-subspace vanishing lemma: if `IsPD ρ` and `D_cat = diag(μ)` (`μ ≥ 0`) with
    `S = {j | 0 < μ j}` satisfies `Tr(Φ(ρ ⊗ D_cat) * (1 ⊗ (1 - P))) = 0`, then every Kraus
    operator maps `H_in ⊗ S` strictly into `H_out ⊗ S`! -/
lemma kraus_vanish_outside_coordEmbed {d₁ d₂ d_c : ℕ}
    (Φ : CPTPMap (d₁ * d_c) (d₂ * d_c))
    {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : IsPD ρ)
    {μ : Fin d_c → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (htr : Matrix.trace
      (Φ.apply (ρ ⊗ₘ diagonal (fun j => (μ j : ℂ))) *
        ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ
          (1 - coordProj (Finset.univ.filter (fun j : Fin d_c => 0 < μ j))))) = 0) :
    let S := Finset.univ.filter (fun j : Fin d_c => 0 < μ j)
    let W := coordEmbed S
    let P := coordProj S
    ∀ k : Fin Φ.r,
      ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)) * Φ.K k *
        (matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) W) = 0 ∧
      ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)) * Φ.K k *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ P) = 0 := by
  intro S W P
  have hP := coordProj_props S
  let D_cat := diagonal (fun j => (μ j : ℂ))
  have hD_psd : IsPSD D_cat := isPSD_diagonal_real hμ
  have hD_zero : ∀ j : Fin d_c, j ∉ S → (D_cat j j).re = 0 := by
    intro j hj
    have hnot : ¬(0 < μ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have h0 : μ j = 0 := le_antisymm (not_lt.mp hnot) (hμ j)
    simp [D_cat, h0]
  have hD_supp := (psd_supported_on_coordProj S hD_psd hD_zero).2.2
  let D_sub := Wᴴ * D_cat * W
  have hD_sub_pd : IsPD D_sub :=
    isPD_coordEmbed_compress_pos_diag S (fun j hj => (Finset.mem_filter.mp hj).2)
  have hρD_pd : IsPD (ρ ⊗ₘ D_sub) := hρ.matTensor hD_sub_pd
  let IW := matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) W
  let Q_out := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)
  have hQ_herm : Q_outᴴ = Q_out := (isHermitian_matTensor isHermitian_one hP.2.2.1).eq
  have hQ_idem : Q_out * Q_out = Q_out := by
    dsimp [Q_out]; rw [matTensor_mul, Matrix.mul_one, hP.2.2.2.1]
  have hlift : IW * (ρ ⊗ₘ D_sub) * IWᴴ = ρ ⊗ₘ D_cat := by
    dsimp [IW]
    rw [matTensor_eq_rect ρ D_sub, matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one, hD_supp]
    rfl
  have hsum_tr :
      (∑ k : Fin Φ.r,
        (Matrix.trace ((ρ ⊗ₘ D_sub) * ((Q_out * Φ.K k * IW)ᴴ * (Q_out * Φ.K k * IW)))).re) = 0 := by
    have h1 : Matrix.trace (Φ.apply (ρ ⊗ₘ D_cat) * Q_out) =
        ∑ k : Fin Φ.r,
          Matrix.trace ((ρ ⊗ₘ D_sub) * ((Q_out * Φ.K k * IW)ᴴ * (Q_out * Φ.K k * IW))) := by
      rw [← hlift, CPTPMap.apply, Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_mul, conjTranspose_mul, hQ_herm]
      calc
        Matrix.trace (Φ.K k * (IW * (ρ ⊗ₘ D_sub) * IWᴴ) * (Φ.K k)ᴴ * Q_out)
            = Matrix.trace (((Φ.K k * IW) * (ρ ⊗ₘ D_sub)) * (IWᴴ * (Φ.K k)ᴴ * Q_out)) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace ((IWᴴ * (Φ.K k)ᴴ * Q_out) * ((Φ.K k * IW) * (ρ ⊗ₘ D_sub))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((IWᴴ * (Φ.K k)ᴴ * (Q_out * Q_out) * (Φ.K k * IW))) * (ρ ⊗ₘ D_sub)) := by
              rw [hQ_idem]; simp [Matrix.mul_assoc]
        _ = Matrix.trace ((ρ ⊗ₘ D_sub) * (IWᴴ * ((Φ.K k)ᴴ * Q_out) * (Q_out * Φ.K k * IW))) := by
              rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have hre := congrArg Complex.re htr
    rw [h1, Complex.re_sum, Complex.zero_re] at hre
    exact hre
  intro k
  let M_k := Q_out * Φ.K k * IW
  have hMk_zero : M_k = 0 := by
    have hk_tr0 : (Matrix.trace ((ρ ⊗ₘ D_sub) * (M_kᴴ * M_k))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        trace_mul_psd_re_nonneg hρD_pd.isPSD
          (isPSD_conjTranspose_mul (Q_out * Φ.K j * IW))).mp hsum_tr k (Finset.mem_univ k)
    have hsq0 : M_kᴴ * M_k = 0 :=
      eq_zero_of_isPD_trace_mul_psd_re_zero hρD_pd (isPSD_conjTranspose_mul M_k) hk_tr0
    ext a b
    by_contra hne
    have hcol : M_k *ᵥ Pi.single b 1 ≠ 0 := by
      intro hz
      have h1 := congrFun hz a
      have h2 : M_k a b = 0 := by simpa [mulVec_single_one] using h1
      exact hne h2
    have hq := vecQuad_conj M_kᴴ (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (Pi.single b 1)
    simp only [Matrix.mul_one, conjTranspose_conjTranspose, hsq0, vecQuad_zero] at hq
    have hpos : 0 < (vecQuad (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (M_k *ᵥ Pi.single b 1)).re :=
      (isPD_one _).2 _ hcol
    rw [← hq] at hpos
    simp at hpos
  refine ⟨hMk_zero, ?_⟩
  have hIW : (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ P =
      IW * matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) Wᴴ := by
    dsimp [IW, P]
    rw [← coordEmbed_mul_conjTranspose S, matTensor_eq_rect, matTensorRect_mul, Matrix.mul_one]
  rw [hIW, ← Matrix.mul_assoc]
  change M_k * matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) Wᴴ = 0
  rw [hMk_zero, Matrix.zero_mul]

/-- Rectangular matrix sandwich linearity over finite sums. -/
lemma rect_sum_sandwich {m₁ m₂ m₃ : ℕ} {ι : Type*} (s : Finset ι)
    (L : Matrix (Fin m₁) (Fin m₂) ℂ) (f : ι → Matrix (Fin m₂) (Fin m₂) ℂ)
    (R : Matrix (Fin m₂) (Fin m₃) ℂ) :
    (∑ i ∈ s, L * f i * R) = L * (∑ i ∈ s, f i) * R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.mul_add, Matrix.add_mul]

/-- Step 5A: Compress any `IsPairwiseNonOrthogonal` catalyst onto `supp(K 0 + K 1)` so that
    `IsPD (K' 0 + K' 1)` holds while preserving `0 < d' ≤ d_c`, non-orthogonality, and commutativity! -/
lemma compress_catalyst_to_joint_pd {d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_c}
    (hX : IsFaithfulExperiment X) (hK : IsPairwiseNonOrthogonal K)
    (hconv : ExactConvertible (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ∃ (d₁_c : ℕ) (K₁ : Experiment 2 d₁_c),
      0 < d₁_c ∧ d₁_c ≤ d_c ∧
      IsPairwiseNonOrthogonal K₁ ∧
      IsPD (K₁ 0 + K₁ 1) ∧
      ExactConvertible (X ⊗ₑ K₁) (Y ⊗ₑ K₁) ∧
      (K 0 * K 1 = K 1 * K 0 → K₁ 0 * K₁ 1 = K₁ 1 * K₁ 0) := by
  have hsum_psd : IsPSD (K 0 + K 1) := (hK.2.1 0).1.add (hK.2.1 1).1
  let U : Matrix (Fin d_c) (Fin d_c) ℂ := hsum_psd.1.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self hsum_psd.1.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hsum_psd.1.eigenvectorUnitary
  let KR := rotateCatalyst K U
  have hKR_conv : ExactConvertible (X ⊗ₑ KR) (Y ⊗ₑ KR) :=
    rotateCatalyst_convertible hU_star hU_mul hconv
  let μ : Fin d_c → ℝ := hsum_psd.1.eigenvalues
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => eigenvalues_nonneg_of_isPSD hsum_psd j
  have hKR_sum : KR 0 + KR 1 = diagonal (fun j => (μ j : ℂ)) := by
    dsimp [KR, rotateCatalyst]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    have hspec : K 0 + K 1 = U * diagonal (fun j => (μ j : ℂ)) * Uᴴ :=
      (hermFuncCalc_id hsum_psd.1).symm
    rw [hspec]
    calc
      Uᴴ * (U * diagonal (fun j => (μ j : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun j => (μ j : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = diagonal (fun j => (μ j : ℂ)) := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hKR_valid : IsValidExperiment KR := by
    intro l
    refine ⟨by simpa [KR, rotateCatalyst] using (hK.2.1 l).1.conj Uᴴ, ?_⟩
    dsimp [KR, rotateCatalyst]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, (hK.2.1 l).2]
  let S := Finset.univ.filter (fun j : Fin d_c => 0 < μ j)
  have hS_pos : 0 < S.card := by
    have htr_sum : (Matrix.trace (KR 0 + KR 1)).re = 2 := by
      rw [trace_add, (hKR_valid 0).2, (hKR_valid 1).2]; norm_num
    rw [hKR_sum] at htr_sum
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re] at htr_sum
    by_contra hcard0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard0)
    have hall0 : ∀ j : Fin d_c, μ j = 0 := by
      intro j
      have hnot : ¬(0 < μ j) := by
        intro hp
        have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
        rw [hemp] at hm; exact Finset.notMem_empty j hm
      exact le_antisymm (not_lt.mp hnot) (hμ_nn j)
    simp [hall0] at htr_sum
  have hS_le : S.card ≤ d_c := by simpa using Finset.card_le_univ S
  let W := coordEmbed S
  let P := coordProj S
  have hWW : Wᴴ * W = 1 := coordEmbed_conjTranspose_mul S
  have hKR_zero : ∀ (l : Fin 2) (j : Fin d_c), j ∉ S → (KR l j j).re = 0 := by
    intro l j hj
    have hnot : ¬(0 < μ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have hμ0 : μ j = 0 := le_antisymm (not_lt.mp hnot) (hμ_nn j)
    have hsum_j := congrFun (congrFun hKR_sum j) j
    have hsum_re : (KR 0 j j).re + (KR 1 j j).re = 0 := by
      have h1 : KR 0 j j + KR 1 j j = 0 := by
        simpa [Matrix.add_apply, diagonal_apply_eq, hμ0] using hsum_j
      have h2 := congrArg Complex.re h1
      simpa [Complex.add_re] using h2
    have h0_nn := (hKR_valid 0).1.diag_re_nonneg j
    have h1_nn := (hKR_valid 1).1.diag_re_nonneg j
    fin_cases l
    · change (KR 0 j j).re = 0; linarith
    · change (KR 1 j j).re = 0; linarith
  have hKR_supp : ∀ l : Fin 2,
      P * KR l = KR l ∧ KR l * P = KR l ∧ W * (Wᴴ * KR l * W) * Wᴴ = KR l :=
    fun l => psd_supported_on_coordProj S (hKR_valid l).1 (hKR_zero l)
  rcases hKR_conv with ⟨Φ, hΦ⟩
  dsimp only [expTensor] at hΦ
  let K₁ : Experiment 2 S.card := fun l => Wᴴ * KR l * W
  have hK₁_psd : ∀ l : Fin 2, IsPSD (K₁ l) := fun l => by
    have h1 : Wᴴ * KR l * W = Wᴴ * KR l * (Wᴴ)ᴴ := by simp
    dsimp [K₁]; rw [h1]; exact (hKR_valid l).1.conj Wᴴ
  have hK₁_sum_pd : IsPD (K₁ 0 + K₁ 1) := by
    have hadd : K₁ 0 + K₁ 1 = Wᴴ * diagonal (fun j => (μ j : ℂ)) * W := by
      dsimp [K₁]; rw [← Matrix.add_mul, ← Matrix.mul_add, hKR_sum]
    rw [hadd]
    exact isPD_coordEmbed_compress_pos_diag S (fun j hj => (Finset.mem_filter.mp hj).2)
  have hJoint_pd : IsPD (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) := by
    have h0_psd : IsPSD (X 0 ⊗ₘ K₁ 0) := (hX 0).1.isPSD.matTensor (hK₁_psd 0)
    have h1_psd : IsPSD (X 1 ⊗ₘ K₁ 1) := (hX 1).1.isPSD.matTensor (hK₁_psd 1)
    refine ⟨(h0_psd.add h1_psd).1, fun v hv => ?_⟩
    rw [vecQuad_add, Complex.add_re]
    have hnn0 := h0_psd.2 v
    have hnn1 := h1_psd.2 v
    by_contra hnot_pos
    have hq0 : (vecQuad (X 0 ⊗ₘ K₁ 0) v).re = 0 := by linarith
    have hq1 : (vecQuad (X 1 ⊗ₘ K₁ 1) v).re = 0 := by linarith
    have hm0 := h0_psd.mulVec_zero_of_vecQuad_zero hq0
    have hm1 := h1_psd.mulVec_zero_of_vecQuad_zero hq1
    have h1K0 : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ K₁ 0) *ᵥ v = 0 := by
      have hmul := congrArg (((matInvPD (hX 0).1) ⊗ₘ (1 : Matrix (Fin S.card) (Fin S.card) ℂ)) *ᵥ ·) hm0
      rw [mulVec_zero, mulVec_mulVec, matTensor_mul, (matInvPD_mul (hX 0).1).2, Matrix.one_mul] at hmul
      exact hmul
    have h1K1 : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ K₁ 1) *ᵥ v = 0 := by
      have hmul := congrArg (((matInvPD (hX 1).1) ⊗ₘ (1 : Matrix (Fin S.card) (Fin S.card) ℂ)) *ᵥ ·) hm1
      rw [mulVec_zero, mulVec_mulVec, matTensor_mul, (matInvPD_mul (hX 1).1).2, Matrix.one_mul] at hmul
      exact hmul
    have h1Ksum : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ (K₁ 0 + K₁ 1)) *ᵥ v = 0 := by
      rw [matTensor_add_right, add_mulVec, h1K0, h1K1, add_zero]
    have hpd_1K : IsPD ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ (K₁ 0 + K₁ 1)) :=
      (isPD_one d₁).matTensor hK₁_sum_pd
    have hpos := hpd_1K.2 v hv
    rw [vecQuad, h1Ksum, dotProduct_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let IW₁ := matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) W
  let IW₂ := matTensorRect (1 : Matrix (Fin d₂) (Fin d₂) ℂ) W
  let Q_out := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)
  have hP_props := coordProj_props S
  have hQ_herm : Q_outᴴ = Q_out := (isHermitian_matTensor isHermitian_one hP_props.2.2.1).eq
  have hQ_idem : Q_out * Q_out = Q_out := by
    dsimp [Q_out]; rw [matTensor_mul, Matrix.mul_one, hP_props.2.2.2.1]
  have hlift_l : ∀ l : Fin 2, IW₁ * (X l ⊗ₘ K₁ l) * IW₁ᴴ = X l ⊗ₘ KR l := by
    intro l
    dsimp [IW₁]
    rw [matTensor_eq_rect (X l) (K₁ l), matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one, (hKR_supp l).2.2]
    rfl
  have hvanish : ∀ k : Fin Φ.r, Q_out * Φ.K k * IW₁ = 0 := by
    have htr0 : Matrix.trace (Φ.apply (X 0 ⊗ₘ KR 0 + X 1 ⊗ₘ KR 1) * Q_out) = 0 := by
      rw [Φ.apply_add, hΦ 0, hΦ 1, Matrix.add_mul, trace_add]
      dsimp [Q_out]
      rw [matTensor_mul, matTensor_mul, matTensor_trace, matTensor_trace]
      have hKR0_1P : KR 0 * (1 - P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, (hKR_supp 0).2.1, sub_self]
      have hKR1_1P : KR 1 * (1 - P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, (hKR_supp 1).2.1, sub_self]
      simp [hKR0_1P, hKR1_1P]
    have hsum_tr : (∑ k : Fin Φ.r,
        (Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) *
          ((Q_out * Φ.K k * IW₁)ᴴ * (Q_out * Φ.K k * IW₁)))).re) = 0 := by
      have h1 : Matrix.trace (Φ.apply (X 0 ⊗ₘ KR 0 + X 1 ⊗ₘ KR 1) * Q_out) =
          ∑ k : Fin Φ.r,
            Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) *
              ((Q_out * Φ.K k * IW₁)ᴴ * (Q_out * Φ.K k * IW₁))) := by
        have hlift_sum : IW₁ * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * IW₁ᴴ = X 0 ⊗ₘ KR 0 + X 1 ⊗ₘ KR 1 := by
          rw [Matrix.mul_add, Matrix.add_mul, hlift_l 0, hlift_l 1]
        rw [← hlift_sum, CPTPMap.apply, Finset.sum_mul, trace_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_mul, conjTranspose_mul, hQ_herm]
        calc
          Matrix.trace (Φ.K k * (IW₁ * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * IW₁ᴴ) * (Φ.K k)ᴴ * Q_out)
              = Matrix.trace (((Φ.K k * IW₁) * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1)) * (IW₁ᴴ * (Φ.K k)ᴴ * Q_out)) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.trace ((IW₁ᴴ * (Φ.K k)ᴴ * Q_out) * ((Φ.K k * IW₁) * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1))) :=
                Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((IW₁ᴴ * (Φ.K k)ᴴ * (Q_out * Q_out) * (Φ.K k * IW₁)) * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1)) := by
                rw [hQ_idem]; simp [Matrix.mul_assoc]
          _ = Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * (IW₁ᴴ * ((Φ.K k)ᴴ * Q_out) * (Q_out * Φ.K k * IW₁))) := by
                rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
      have hre := congrArg Complex.re htr0
      rw [h1, Complex.re_sum, Complex.zero_re] at hre
      exact hre
    intro k
    let M_k := Q_out * Φ.K k * IW₁
    have hk_tr0 : (Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * (M_kᴴ * M_k))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        trace_mul_psd_re_nonneg hJoint_pd.isPSD
          (isPSD_conjTranspose_mul (Q_out * Φ.K j * IW₁))).mp hsum_tr k (Finset.mem_univ k)
    have hsq0 : M_kᴴ * M_k = 0 :=
      eq_zero_of_isPD_trace_mul_psd_re_zero hJoint_pd (isPSD_conjTranspose_mul M_k) hk_tr0
    ext a b
    by_contra hne
    have hcol : M_k *ᵥ Pi.single b 1 ≠ 0 := by
      intro hz
      have h1 := congrFun hz a
      have h2 : M_k a b = 0 := by simpa [mulVec_single_one] using h1
      exact hne h2
    have hq := vecQuad_conj M_kᴴ (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (Pi.single b 1)
    simp only [Matrix.mul_one, conjTranspose_conjTranspose, hsq0, vecQuad_zero] at hq
    have hpos : 0 < (vecQuad (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (M_k *ᵥ Pi.single b 1)).re :=
      (isPD_one _).2 _ hcol
    rw [← hq] at hpos
    simp at hpos
  -- Build compressed CPTP channel `Φ₁`:
  let Φ₁ : CPTPMap (d₁ * S.card) (d₂ * S.card) :=
    { r := Φ.r
      K := fun k => IW₂ᴴ * Φ.K k * IW₁
      trace_preserving := by
        have hIW₂_mul : IW₂ * IW₂ᴴ = (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P := by
          dsimp [IW₂, P]
          rw [← coordEmbed_mul_conjTranspose S, matTensorRect_conjTranspose, conjTranspose_one,
            matTensorRect_mul, Matrix.mul_one, matTensor_eq_rect]
        have hterm : ∀ k : Fin Φ.r,
            (IW₂ᴴ * Φ.K k * IW₁)ᴴ * (IW₂ᴴ * Φ.K k * IW₁) = IW₁ᴴ * ((Φ.K k)ᴴ * Φ.K k) * IW₁ := by
          intro k
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          have hP_K : ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P) * Φ.K k * IW₁ = Φ.K k * IW₁ := by
            have h0 := hvanish k
            dsimp [Q_out] at h0
            have hsplit : (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P) +
                (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P = 1 := by
              rw [← matTensor_add_right, sub_add_cancel, matTensor_one]
            calc
              ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P) * Φ.K k * IW₁
                  = ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P) +
                      (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P) * Φ.K k * IW₁ -
                    ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)) * Φ.K k * IW₁ := by
                      rw [Matrix.add_mul, Matrix.add_mul, add_sub_cancel_left]
              _ = Φ.K k * IW₁ := by rw [hsplit, Matrix.one_mul, h0, sub_zero]
          calc
            IW₁ᴴ * ((Φ.K k)ᴴ * IW₂) * (IW₂ᴴ * Φ.K k * IW₁)
                = IW₁ᴴ * (Φ.K k)ᴴ * ((IW₂ * IW₂ᴴ) * Φ.K k * IW₁) := by simp [Matrix.mul_assoc]
            _ = IW₁ᴴ * ((Φ.K k)ᴴ * Φ.K k) * IW₁ := by
                  rw [hIW₂_mul, hP_K]; simp [Matrix.mul_assoc]
        simp_rw [hterm]
        rw [rect_sum_sandwich, Φ.trace_preserving, Matrix.mul_one]
        dsimp [IW₁]
        rw [matTensorRect_conjTranspose, conjTranspose_one, matTensorRect_mul,
          Matrix.mul_one, hWW, ← matTensor_eq_rect, matTensor_one] }
  have hΦ₁_act : ∀ l : Fin 2, Φ₁.apply (X l ⊗ₘ K₁ l) = Y l ⊗ₘ K₁ l := by
    intro l
    change (∑ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ K₁ l) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ) = Y l ⊗ₘ K₁ l
    have hpull : (∑ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ K₁ l) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ) =
        IW₂ᴴ * Φ.apply (X l ⊗ₘ KR l) * IW₂ := by
      conv_rhs => unfold CPTPMap.apply
      rw [← rect_sum_sandwich]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ K₁ l) * (IW₁ᴴ * ((Φ.K k)ᴴ * IW₂))
            = IW₂ᴴ * (Φ.K k * (IW₁ * (X l ⊗ₘ K₁ l) * IW₁ᴴ) * (Φ.K k)ᴴ) * IW₂ := by
              simp [Matrix.mul_assoc]
        _ = IW₂ᴴ * (Φ.K k * (X l ⊗ₘ KR l) * (Φ.K k)ᴴ) * IW₂ := by rw [hlift_l l]
    rw [hpull, hΦ l]
    dsimp [IW₂, K₁]
    rw [matTensor_eq_rect (Y l) (KR l), matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  have hK₁_valid : IsValidExperiment K₁ := by
    intro l
    refine ⟨hK₁_psd l, ?_⟩
    dsimp [K₁]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, coordEmbed_mul_conjTranspose,
      (hKR_supp l).1, (hKR_valid l).2]
  have hK₁_nonorth : IsPairwiseNonOrthogonal K₁ := by
    refine ⟨hS_pos, hK₁_valid, fun i j => ?_⟩
    have htr_eq : Matrix.trace (K₁ i * K₁ j) = Matrix.trace (K i * K j) := by
      dsimp [K₁]
      calc
        Matrix.trace ((Wᴴ * KR i * W) * (Wᴴ * KR j * W))
            = Matrix.trace (((Wᴴ * KR i * W) * (Wᴴ * KR j)) * W) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (W * ((Wᴴ * KR i * W) * (Wᴴ * KR j))) := Matrix.trace_mul_comm _ W
        _ = Matrix.trace ((W * Wᴴ) * KR i * (W * Wᴴ) * KR j) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (KR i * KR j) := by
              rw [coordEmbed_mul_conjTranspose, (hKR_supp i).1, (hKR_supp i).2.1]
        _ = Matrix.trace (((Uᴴ * K i * U) * (Uᴴ * K j)) * U) := by
              dsimp [KR, rotateCatalyst]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (U * ((Uᴴ * K i * U) * (Uᴴ * K j))) := Matrix.trace_mul_comm _ U
        _ = Matrix.trace ((U * Uᴴ) * K i * (U * Uᴴ) * K j) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (K i * K j) := by
              rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    rw [htr_eq]
    exact hK.2.2 i j
  refine ⟨S.card, K₁, hS_pos, hS_le, hK₁_nonorth, hK₁_sum_pd, ⟨Φ₁, hΦ₁_act⟩, ?_⟩
  intro hcomm
  have hKR_comm : KR 0 * KR 1 = KR 1 * KR 0 := by
    dsimp [KR, rotateCatalyst]
    calc
      (Uᴴ * K 0 * U) * (Uᴴ * K 1 * U)
          = Uᴴ * (K 0 * (U * Uᴴ) * K 1) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (K 0 * K 1) * U := by rw [hU_mul, Matrix.mul_one]
      _ = Uᴴ * (K 1 * K 0) * U := by rw [hcomm]
      _ = Uᴴ * (K 1 * (U * Uᴴ) * K 0) * U := by rw [hU_mul, Matrix.mul_one]
      _ = (Uᴴ * K 1 * U) * (Uᴴ * K 0 * U) := by simp [Matrix.mul_assoc]
  dsimp [K₁]
  calc
    (Wᴴ * KR 0 * W) * (Wᴴ * KR 1 * W)
        = Wᴴ * (KR 0 * (W * Wᴴ) * KR 1) * W := by simp [Matrix.mul_assoc]
    _ = Wᴴ * (KR 0 * KR 1) * W := by rw [coordEmbed_mul_conjTranspose, (hKR_supp 0).2.1]
    _ = Wᴴ * (KR 1 * KR 0) * W := by rw [hKR_comm]
    _ = Wᴴ * (KR 1 * (W * Wᴴ) * KR 0) * W := by rw [coordEmbed_mul_conjTranspose, (hKR_supp 1).2.1]
    _ = (Wᴴ * KR 1 * W) * (Wᴴ * KR 0 * W) := by simp [Matrix.mul_assoc]

/-- Step 5B: Given `IsPD (K 0 + K 1)`, compress onto `supp(K 0)` using the composite-space
    intertwining identity `Φ†(1 ⊗ P) = 1 ⊗ P`, making row `0` strictly positive definite (`IsPD`)
    while preserving any prior `IsPD (K 1)`! -/
lemma compress_catalyst_row0_to_pd {d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_c}
    (hX : IsFaithfulExperiment X) (hY : ∀ l : Fin 2, Matrix.trace (Y l) = 1)
    (hK : IsPairwiseNonOrthogonal K) (hK_sum : IsPD (K 0 + K 1))
    (hconv : ExactConvertible (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ∃ (d'_c : ℕ) (L : Experiment 2 d'_c),
      0 < d'_c ∧ d'_c ≤ d_c ∧
      IsPairwiseNonOrthogonal L ∧
      IsPD (L 0) ∧
      (IsPD (K 1) → IsPD (L 1)) ∧
      IsPD (L 0 + L 1) ∧
      ExactConvertible (X ⊗ₑ L) (Y ⊗ₑ L) ∧
      (K 0 * K 1 = K 1 * K 0 → L 0 * L 1 = L 1 * L 0) := by
  have hK0_psd : IsPSD (K 0) := (hK.2.1 0).1
  let U : Matrix (Fin d_c) (Fin d_c) ℂ := hK0_psd.1.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK0_psd.1.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK0_psd.1.eigenvectorUnitary
  let KR := rotateCatalyst K U
  have hKR_conv : ExactConvertible (X ⊗ₑ KR) (Y ⊗ₑ KR) :=
    rotateCatalyst_convertible hU_star hU_mul hconv
  let eig₀ : Fin d_c → ℝ := hK0_psd.1.eigenvalues
  have heig_nn : ∀ j, 0 ≤ eig₀ j := fun j => eigenvalues_nonneg_of_isPSD hK0_psd j
  have hKR0_diag : KR 0 = diagonal (fun j => (eig₀ j : ℂ)) := by
    dsimp [KR, rotateCatalyst]
    have hspec : K 0 = U * diagonal (fun j => (eig₀ j : ℂ)) * Uᴴ := (hermFuncCalc_id hK0_psd.1).symm
    rw [hspec]
    calc
      Uᴴ * (U * diagonal (fun j => (eig₀ j : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun j => (eig₀ j : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = diagonal (fun j => (eig₀ j : ℂ)) := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hKR_valid : IsValidExperiment KR := by
    intro l
    refine ⟨by simpa [KR, rotateCatalyst] using (hK.2.1 l).1.conj Uᴴ, ?_⟩
    dsimp [KR, rotateCatalyst]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, (hK.2.1 l).2]
  have hKR_sum_pd : IsPD (KR 0 + KR 1) := by
    have heq : KR 0 + KR 1 = Uᴴ * (K 0 + K 1) * U := by
      dsimp [KR, rotateCatalyst]; rw [← Matrix.add_mul, ← Matrix.mul_add]
    rw [heq]
    refine ⟨by simpa using (hK_sum.isPSD.conj Uᴴ).1, fun v hv => ?_⟩
    have hc := vecQuad_conj Uᴴ (K 0 + K 1) v
    simp only [conjTranspose_conjTranspose] at hc
    rw [hc]
    apply hK_sum.2 (U *ᵥ v)
    intro hz
    apply hv
    calc
      v = (1 : Matrix (Fin d_c) (Fin d_c) ℂ) *ᵥ v := (one_mulVec v).symm
      _ = (Uᴴ * U) *ᵥ v := by rw [hU_star]
      _ = Uᴴ *ᵥ (U *ᵥ v) := (mulVec_mulVec v Uᴴ U).symm
      _ = 0 := by rw [hz, mulVec_zero]
  let S := Finset.univ.filter (fun j : Fin d_c => 0 < eig₀ j)
  have hS_pos : 0 < S.card := by
    have htr0 : (Matrix.trace (KR 0)).re = 1 := by rw [(hKR_valid 0).2]; norm_num
    rw [hKR0_diag] at htr0
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re] at htr0
    by_contra hcard0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard0)
    have hall0 : ∀ j : Fin d_c, eig₀ j = 0 := by
      intro j
      have hnot : ¬(0 < eig₀ j) := by
        intro hp
        have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
        rw [hemp] at hm; exact Finset.notMem_empty j hm
      exact le_antisymm (not_lt.mp hnot) (heig_nn j)
    simp [hall0] at htr0
  have hS_le : S.card ≤ d_c := by simpa using Finset.card_le_univ S
  let W := coordEmbed S
  let P := coordProj S
  have hP := coordProj_props S
  have hWW : Wᴴ * W = 1 := coordEmbed_conjTranspose_mul S
  have hKR0_zero : ∀ j : Fin d_c, j ∉ S → (KR 0 j j).re = 0 := by
    intro j hj
    have hnot : ¬(0 < eig₀ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have h0 : eig₀ j = 0 := le_antisymm (not_lt.mp hnot) (heig_nn j)
    simp [hKR0_diag, h0]
  have hKR0_supp := psd_supported_on_coordProj S (hKR_valid 0).1 hKR0_zero
  rcases hKR_conv with ⟨Φ, hΦ⟩
  dsimp only [expTensor] at hΦ
  -- Direction 1: `((1 ⊗ (1 - P)) Φ.K k (1 ⊗ P)) = 0` from row 0!
  have htr_row0 : Matrix.trace
      (Φ.apply (X 0 ⊗ₘ diagonal (fun j => (eig₀ j : ℂ))) *
        ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P))) = 0 := by
    rw [← hKR0_diag, hΦ 0, matTensor_mul, matTensor_trace]
    have h0 : KR 0 * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hKR0_supp.2.1, sub_self]
    rw [h0, trace_zero, mul_zero]
  have hI1 : ∀ k : Fin Φ.r,
      ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)) * Φ.K k *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ P) = 0 :=
    fun k => (kraus_vanish_outside_coordEmbed Φ (hX 0).1 heig_nn htr_row0 k).2
  -- Direction 2: Prove `Φ.dualApply (1 ⊗ P) = 1 ⊗ P` on the composite input space!
  let Q_in := (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ P
  let Q_out := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P
  let Q_out_c := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)
  let B_op := Φ.dualApply Q_out
  have hQin_H : Q_in.IsHermitian := isHermitian_matTensor isHermitian_one hP.1
  have hQin_idem : Q_in * Q_in = Q_in := by
    dsimp [Q_in]; rw [matTensor_mul, Matrix.mul_one, hP.2.1]
  have hQout_psd : IsPSD Q_out := isPSD_one_matTensor hP.2.2.2.2.1
  have hQout_c_psd : IsPSD Q_out_c := isPSD_one_matTensor hP.2.2.2.2.2
  have hQout_c_H : Q_out_cᴴ = Q_out_c := hQout_c_psd.1.eq
  have hQout_c_idem : Q_out_c * Q_out_c = Q_out_c := by
    dsimp [Q_out_c]; rw [matTensor_mul, Matrix.mul_one, hP.2.2.2.1]
  have hQout_sum : Q_out + Q_out_c = 1 := by
    dsimp [Q_out, Q_out_c]; rw [← matTensor_add_right, add_sub_cancel, matTensor_one]
  have hB_psd : IsPSD B_op := Φ.dualApply_psd hQout_psd
  have h1B_eq : 1 - B_op = Φ.dualApply Q_out_c := by
    have hdual_sum : Φ.dualApply Q_out + Φ.dualApply Q_out_c = 1 := by
      calc
        Φ.dualApply Q_out + Φ.dualApply Q_out_c
            = Φ.dualApply (Q_out + Q_out_c) := by
              unfold CPTPMap.dualApply
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by
                rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = 1 := by rw [hQout_sum, Φ.dualApply_one]
    dsimp [B_op]; rw [← hdual_sum, add_sub_cancel_left]
  have h1B_Qin_zero : (1 - B_op) * Q_in = 0 := by
    rw [h1B_eq]
    unfold CPTPMap.dualApply
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      (Φ.K k)ᴴ * Q_out_c * Φ.K k * Q_in
          = (Φ.K k)ᴴ * (Q_out_c * Q_out_c) * Φ.K k * Q_in := by rw [hQout_c_idem]
      _ = ((Φ.K k)ᴴ * Q_out_c) * (Q_out_c * Φ.K k * Q_in) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hI1 k, Matrix.mul_zero]
  have hB_Qin : B_op * Q_in = Q_in := by
    have h := h1B_Qin_zero
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hQin_B : Q_in * B_op = Q_in := by
    have h := congrArg conjTranspose hB_Qin
    rw [conjTranspose_mul, hQin_H.eq, hB_psd.1.eq] at h
    exact h
  let D_op := B_op - Q_in
  have hD_pair := isPSD_sub_proj_of_comm hB_psd hQin_H hQin_idem hB_Qin hQin_B
  have hD_fact : D_op = (1 - Q_in) * B_op * (1 - Q_in) := hD_pair.1
  have hD_psd : IsPSD D_op := hD_pair.2
  have hQin_D : Q_in * D_op = 0 := by
    dsimp [D_op]
    rw [Matrix.mul_sub, hQin_B, hQin_idem, sub_self]
  -- Evaluate `Tr((X 1 ⊗ (KR 0 + KR 1)) * D_op) = 0`!
  have htr_D_zero : Matrix.trace ((X 1 ⊗ₘ (KR 0 + KR 1)) * D_op) = 0 := by
    rw [matTensor_add_right, Matrix.add_mul, trace_add]
    have hterm0 : (X 1 ⊗ₘ KR 0) * D_op = 0 := by
      have hX1_KR0 : (X 1 ⊗ₘ KR 0) * Q_in = X 1 ⊗ₘ KR 0 := by
        dsimp [Q_in]; rw [matTensor_mul, Matrix.mul_one, hKR0_supp.2.1]
      calc
        (X 1 ⊗ₘ KR 0) * D_op = ((X 1 ⊗ₘ KR 0) * Q_in) * D_op := by rw [hX1_KR0]
        _ = (X 1 ⊗ₘ KR 0) * (Q_in * D_op) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQin_D, Matrix.mul_zero]
    have hterm1 : Matrix.trace ((X 1 ⊗ₘ KR 1) * D_op) = 0 := by
      dsimp [D_op, B_op]
      rw [Matrix.mul_sub, trace_sub, ← Φ.trace_apply_mul (X 1 ⊗ₘ KR 1) Q_out, hΦ 1]
      dsimp [Q_out, Q_in]
      rw [matTensor_mul, matTensor_mul, matTensor_trace, matTensor_trace,
        Matrix.mul_one, Matrix.mul_one, hY 1, (hX 1).2, one_mul]
      exact sub_self _
    rw [hterm0, trace_zero, zero_add, hterm1]
  have hD_zero : D_op = 0 :=
    eq_zero_of_isPD_trace_mul_psd_re_zero
      ((hX 1).1.matTensor hKR_sum_pd) hD_psd (by rw [htr_D_zero]; simp)
  have hB_eq_Qin : B_op = Q_in := sub_eq_zero.mp hD_zero
  -- Deduce `Q_out * Φ.K k * (1 - Q_in) = 0` for every `k`!
  have hI2 : ∀ k : Fin Φ.r, Q_out * Φ.K k * (1 - Q_in) = 0 := by
    have hsum0 : (∑ k : Fin Φ.r,
        (Q_out * Φ.K k * (1 - Q_in))ᴴ * (Q_out * Φ.K k * (1 - Q_in))) = 0 := by
      have hQout_H : Q_outᴴ = Q_out := hQout_psd.1.eq
      have hQout_idem : Q_out * Q_out = Q_out := by
        dsimp [Q_out]; rw [matTensor_mul, Matrix.mul_one, hP.2.1]
      have h1Q_H : (1 - Q_in)ᴴ = 1 - Q_in := by
        rw [conjTranspose_sub, conjTranspose_one, hQin_H.eq]
      have hrew : ∀ k : Fin Φ.r,
          (Q_out * Φ.K k * (1 - Q_in))ᴴ * (Q_out * Φ.K k * (1 - Q_in)) =
          (1 - Q_in) * ((Φ.K k)ᴴ * Q_out * Φ.K k) * (1 - Q_in) := by
        intro k
        rw [conjTranspose_mul, conjTranspose_mul, h1Q_H, hQout_H]
        calc
          (1 - Q_in) * ((Φ.K k)ᴴ * Q_out) * (Q_out * Φ.K k * (1 - Q_in))
              = (1 - Q_in) * ((Φ.K k)ᴴ * (Q_out * Q_out) * Φ.K k) * (1 - Q_in) := by
                simp [Matrix.mul_assoc]
          _ = (1 - Q_in) * ((Φ.K k)ᴴ * Q_out * Φ.K k) * (1 - Q_in) := by rw [hQout_idem]
      simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum]
      change (1 - Q_in) * B_op * (1 - Q_in) = 0
      rw [← hD_fact, hD_zero]
    intro k
    let N_k := Q_out * Φ.K k * (1 - Q_in)
    have htr_sum : (∑ j : Fin Φ.r, (Matrix.trace ((Q_out * Φ.K j * (1 - Q_in))ᴴ *
        (Q_out * Φ.K j * (1 - Q_in)))).re) = 0 := by
      rw [← Complex.re_sum, ← trace_sum, hsum0, trace_zero, Complex.zero_re]
    have hk0 : (Matrix.trace (N_kᴴ * N_k)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        (isPSD_conjTranspose_mul (Q_out * Φ.K j * (1 - Q_in))).trace_re_nonneg).mp
        htr_sum k (Finset.mem_univ k)
    have hNk_sq : N_kᴴ * N_k = 0 := by
      have h1 : Matrix.trace (1 * (N_kᴴ * N_k)) = Matrix.trace (N_kᴴ * N_k) := by rw [Matrix.one_mul]
      exact eq_zero_of_isPD_trace_mul_psd_re_zero (isPD_one _) (isPSD_conjTranspose_mul N_k)
        (by rw [h1]; exact hk0)
    ext a b
    by_contra hne
    have hcol : N_k *ᵥ Pi.single b 1 ≠ 0 := by
      intro hz
      have h1 := congrFun hz a
      have h2 : N_k a b = 0 := by simpa [mulVec_single_one] using h1
      exact hne h2
    have hq := vecQuad_conj N_kᴴ (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (Pi.single b 1)
    simp only [Matrix.mul_one, conjTranspose_conjTranspose, hNk_sq, vecQuad_zero] at hq
    have hpos := (isPD_one _).2 (N_k *ᵥ Pi.single b 1) hcol
    rw [← hq] at hpos; simp at hpos
  -- Exact intertwining `(1 ⊗ P) * Φ.K k = Φ.K k * (1 ⊗ P)`!
  have hIntertwine : ∀ k : Fin Φ.r, Q_out * Φ.K k = Φ.K k * Q_in := by
    intro k
    have h1 : Q_out * Φ.K k * Q_in = Φ.K k * Q_in := by
      have hz := hI1 k
      change Q_out_c * Φ.K k * Q_in = 0 at hz
      calc
        Q_out * Φ.K k * Q_in
            = (Q_out + Q_out_c) * Φ.K k * Q_in - Q_out_c * Φ.K k * Q_in := by
              rw [Matrix.add_mul, Matrix.add_mul, add_sub_cancel_right]
        _ = Φ.K k * Q_in := by rw [hQout_sum, Matrix.one_mul, hz, sub_zero]
    have h2 := hI2 k
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
    rw [h2, h1]
  -- Build compressed channel `Φ'` on `Fin (d₁ * S.card) → Fin (d₂ * S.card)`:
  let IW₁ := matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) W
  let IW₂ := matTensorRect (1 : Matrix (Fin d₂) (Fin d₂) ℂ) W
  have hIW₁_mul : IW₁ * IW₁ᴴ = Q_in := by
    dsimp [IW₁, Q_in, P]
    rw [← coordEmbed_mul_conjTranspose S, matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, Matrix.mul_one, matTensor_eq_rect]
  have hIW₂_mul : IW₂ * IW₂ᴴ = Q_out := by
    dsimp [IW₂, Q_out, P]
    rw [← coordEmbed_mul_conjTranspose S, matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, Matrix.mul_one, matTensor_eq_rect]
  let Φ' : CPTPMap (d₁ * S.card) (d₂ * S.card) :=
    { r := Φ.r
      K := fun k => IW₂ᴴ * Φ.K k * IW₁
      trace_preserving := by
        have hterm : ∀ k : Fin Φ.r,
            (IW₂ᴴ * Φ.K k * IW₁)ᴴ * (IW₂ᴴ * Φ.K k * IW₁) = IW₁ᴴ * ((Φ.K k)ᴴ * Q_out * Φ.K k) * IW₁ := by
          intro k
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          calc
            IW₁ᴴ * ((Φ.K k)ᴴ * IW₂) * (IW₂ᴴ * Φ.K k * IW₁)
                = IW₁ᴴ * ((Φ.K k)ᴴ * (IW₂ * IW₂ᴴ) * Φ.K k) * IW₁ := by simp [Matrix.mul_assoc]
            _ = IW₁ᴴ * ((Φ.K k)ᴴ * Q_out * Φ.K k) * IW₁ := by rw [hIW₂_mul]
        simp_rw [hterm]
        rw [rect_sum_sandwich]
        change IW₁ᴴ * B_op * IW₁ = 1
        rw [hB_eq_Qin, ← hIW₁_mul]
        have hIW₁_id : IW₁ᴴ * IW₁ = 1 := by
          dsimp [IW₁]
          rw [matTensorRect_conjTranspose, conjTranspose_one, matTensorRect_mul,
            Matrix.mul_one, hWW, ← matTensor_eq_rect, matTensor_one]
        calc
          IW₁ᴴ * (IW₁ * IW₁ᴴ) * IW₁ = (IW₁ᴴ * IW₁) * (IW₁ᴴ * IW₁) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hIW₁_id, Matrix.mul_one] }
  have hΦ'_sub : ∀ l : Fin 2,
      Φ'.apply (X l ⊗ₘ (Wᴴ * KR l * W)) = Y l ⊗ₘ (Wᴴ * KR l * W) := by
    intro l
    change (∑ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ (Wᴴ * KR l * W)) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ) =
      Y l ⊗ₘ (Wᴴ * KR l * W)
    have hlift : IW₁ * (X l ⊗ₘ (Wᴴ * KR l * W)) * IW₁ᴴ = Q_in * (X l ⊗ₘ KR l) * Q_in := by
      have hW_assoc : W * (Wᴴ * KR l * W) * Wᴴ = P * KR l * P := by
        dsimp [P, W]; rw [← coordEmbed_mul_conjTranspose S]; simp [Matrix.mul_assoc]
      dsimp [IW₁, Q_in]
      rw [matTensor_eq_rect (X l) (Wᴴ * KR l * W), matTensorRect_conjTranspose, conjTranspose_one,
        matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one, hW_assoc,
        matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.mul_one, matTensor_eq_rect]
    have hterm : ∀ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ (Wᴴ * KR l * W)) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ =
        IW₂ᴴ * (Q_out * (Φ.K k * (X l ⊗ₘ KR l) * (Φ.K k)ᴴ) * Q_out) * IW₂ := by
      intro k
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      have hK_star_Q : Q_in * (Φ.K k)ᴴ = (Φ.K k)ᴴ * Q_out := by
        have h := congrArg conjTranspose (hIntertwine k)
        rw [conjTranspose_mul, conjTranspose_mul, hQout_psd.1.eq, hQin_H.eq] at h
        exact h.symm
      calc
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ (Wᴴ * KR l * W)) * (IW₁ᴴ * ((Φ.K k)ᴴ * IW₂))
            = IW₂ᴴ * (Φ.K k * (IW₁ * (X l ⊗ₘ (Wᴴ * KR l * W)) * IW₁ᴴ) * (Φ.K k)ᴴ) * IW₂ := by
              simp [Matrix.mul_assoc]
        _ = IW₂ᴴ * ((Φ.K k * Q_in) * (X l ⊗ₘ KR l) * (Q_in * (Φ.K k)ᴴ)) * IW₂ := by
              rw [hlift]; simp [Matrix.mul_assoc]
        _ = IW₂ᴴ * (Q_out * (Φ.K k * (X l ⊗ₘ KR l) * (Φ.K k)ᴴ) * Q_out) * IW₂ := by
              rw [← hIntertwine k, hK_star_Q]; simp [Matrix.mul_assoc]
    simp_rw [hterm]
    rw [rect_sum_sandwich, rect_sum_sandwich]
    change IW₂ᴴ * (Q_out * Φ.apply (X l ⊗ₘ KR l) * Q_out) * IW₂ = Y l ⊗ₘ (Wᴴ * KR l * W)
    rw [hΦ l, ← hIW₂_mul]
    have hIW₂_id : IW₂ᴴ * IW₂ = 1 := by
      dsimp [IW₂]
      rw [matTensorRect_conjTranspose, conjTranspose_one, matTensorRect_mul,
        Matrix.mul_one, hWW, ← matTensor_eq_rect, matTensor_one]
    calc
      IW₂ᴴ * ((IW₂ * IW₂ᴴ) * (Y l ⊗ₘ KR l) * (IW₂ * IW₂ᴴ)) * IW₂
          = (IW₂ᴴ * IW₂) * (IW₂ᴴ * (Y l ⊗ₘ KR l) * IW₂) * (IW₂ᴴ * IW₂) := by simp [Matrix.mul_assoc]
      _ = IW₂ᴴ * (Y l ⊗ₘ KR l) * IW₂ := by rw [hIW₂_id, Matrix.one_mul, Matrix.mul_one]
      _ = Y l ⊗ₘ (Wᴴ * KR l * W) := by
            dsimp [IW₂]
            rw [matTensor_eq_rect (Y l) (KR l), matTensorRect_conjTranspose, conjTranspose_one,
              matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one]
            rfl
  -- Check `0 < (Tr (Wᴴ * KR 1 * W)).re` from non-orthogonality `0 < (Tr (K 0 * K 1)).re`!
  let L₀ := Wᴴ * KR 0 * W
  let M₁ := Wᴴ * KR 1 * W
  have hL₀_pd : IsPD L₀ := by
    dsimp [L₀]
    rw [hKR0_diag]
    exact isPD_coordEmbed_compress_pos_diag S (fun j hj => (Finset.mem_filter.mp hj).2)
  have hM₁_psd : IsPSD M₁ := by
    have h1 : Wᴴ * KR 1 * W = Wᴴ * KR 1 * (Wᴴ)ᴴ := by simp
    dsimp [M₁]; rw [h1]; exact (hKR_valid 1).1.conj Wᴴ
  let t₁ : ℝ := (Matrix.trace M₁).re
  have ht₁_pos : 0 < t₁ := by
    by_contra hnot
    have ht₁_zero : t₁ = 0 := le_antisymm (not_lt.mp hnot) hM₁_psd.trace_re_nonneg
    have hM₁_zero : M₁ = 0 :=
      eq_zero_of_isPD_trace_mul_psd_re_zero (isPD_one _) hM₁_psd
        (by rw [Matrix.one_mul]; exact ht₁_zero)
    have htr_prod : Matrix.trace (K 0 * K 1) = 0 := by
      calc
        Matrix.trace (K 0 * K 1)
            = Matrix.trace (U * ((Uᴴ * K 0 * U) * (Uᴴ * K 1))) := by
              have h1 : U * ((Uᴴ * K 0 * U) * (Uᴴ * K 1)) = (U * Uᴴ) * K 0 * (U * Uᴴ) * K 1 := by
                simp [Matrix.mul_assoc]
              rw [h1, hU_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.trace (((Uᴴ * K 0 * U) * (Uᴴ * K 1)) * U) := Matrix.trace_mul_comm U _
        _ = Matrix.trace (KR 0 * KR 1) := by dsimp [KR, rotateCatalyst]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (W * (L₀ * Wᴴ * KR 1)) := by
              have h1 : W * (L₀ * Wᴴ * KR 1) = (W * L₀ * Wᴴ) * KR 1 := by simp [Matrix.mul_assoc]
              rw [h1]; dsimp [L₀]; rw [hKR0_supp.2.2]
        _ = Matrix.trace ((L₀ * Wᴴ * KR 1) * W) := Matrix.trace_mul_comm W _
        _ = Matrix.trace (L₀ * M₁) := by dsimp [M₁]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hM₁_zero, Matrix.mul_zero, trace_zero]
    have hpos := hK.2.2 0 1
    rw [htr_prod, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let L : Experiment 2 S.card := ![L₀, ((t₁⁻¹ : ℝ) : ℂ) • M₁]
  have hL_conv : ExactConvertible (X ⊗ₑ L) (Y ⊗ₑ L) := by
    refine ⟨Φ', fun l => ?_⟩
    fin_cases l
    · exact hΦ'_sub 0
    · change Φ'.apply (X 1 ⊗ₘ L 1) = Y 1 ⊗ₘ L 1
      have hL1_def : L 1 = ((t₁⁻¹ : ℝ) : ℂ) • M₁ := rfl
      have hsmul : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (B : Matrix (Fin S.card) (Fin S.card) ℂ),
          A ⊗ₘ (c • B) = c • (A ⊗ₘ B) := by
        intro m A c B; ext p q; simp [matTensor_apply, mul_left_comm]
      rw [hL1_def, hsmul, hsmul, Φ'.apply_smul, hΦ'_sub 1]
  have hL1_psd : IsPSD (L 1) := hM₁_psd.smul_real (inv_nonneg.mpr (le_of_lt ht₁_pos))
  have hL_valid : IsValidExperiment L := by
    intro l
    fin_cases l
    · refine ⟨hL₀_pd.isPSD, ?_⟩
      change Matrix.trace (Wᴴ * KR 0 * W) = 1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, coordEmbed_mul_conjTranspose,
        hKR0_supp.1, (hKR_valid 0).2]
    · refine ⟨hL1_psd, ?_⟩
      change Matrix.trace (((t₁⁻¹ : ℝ) : ℂ) • M₁) = 1
      rw [trace_smul, smul_eq_mul]
      have him : (Matrix.trace M₁).im = 0 := isHermitian_trace_im_zero hM₁_psd.1
      have htrM : Matrix.trace M₁ = (t₁ : ℂ) := by
        apply Complex.ext <;> simp [t₁, him]
      rw [htrM]
      norm_cast
      exact inv_mul_cancel₀ (ne_of_gt ht₁_pos)
  have hL_sum_pd : IsPD (L 0 + L 1) := by
    refine ⟨(hL₀_pd.isPSD.add hL1_psd).1, fun v hv => ?_⟩
    rw [vecQuad_add, Complex.add_re]
    exact add_pos_of_pos_of_nonneg (hL₀_pd.2 v hv) (hL1_psd.2 v)
  have hL_nonorth : IsPairwiseNonOrthogonal L := by
    refine ⟨hS_pos, hL_valid, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · by_contra hnot
      have hz : (Matrix.trace (L 0 * L 0)).re = 0 :=
        le_antisymm (not_lt.mp hnot) (trace_mul_psd_re_nonneg hL₀_pd.isPSD hL₀_pd.isPSD)
      have h0 := eq_zero_of_isPD_trace_mul_psd_re_zero hL₀_pd hL₀_pd.isPSD hz
      have htr1 : Matrix.trace L₀ = 1 := (hL_valid 0).2
      rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · by_contra hnot
      have hz : (Matrix.trace (L 0 * L 1)).re = 0 :=
        le_antisymm (not_lt.mp hnot) (trace_mul_psd_re_nonneg hL₀_pd.isPSD hL1_psd)
      have h0 := eq_zero_of_isPD_trace_mul_psd_re_zero hL₀_pd hL1_psd hz
      have htr1 := (hL_valid 1).2
      rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · rw [Matrix.trace_mul_comm]
      by_contra hnot
      have hz : (Matrix.trace (L 0 * L 1)).re = 0 :=
        le_antisymm (not_lt.mp hnot) (trace_mul_psd_re_nonneg hL₀_pd.isPSD hL1_psd)
      have h0 := eq_zero_of_isPD_trace_mul_psd_re_zero hL₀_pd hL1_psd hz
      have htr1 := (hL_valid 1).2
      rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · have hsq : IsPSD (L 1 * L 1) := by
        have hL1_sq : L 1 * L 1 = L 1 * (L 1)ᴴ := by rw [hL1_psd.1.eq]
        rw [hL1_sq]
        exact isPSD_mul_conjTranspose (L 1)
      by_contra hnot
      have hz : (Matrix.trace (L 1 * L 1)).re = 0 :=
        le_antisymm (not_lt.mp hnot) hsq.trace_re_nonneg
      have hsq0 : L 1 * L 1 = 0 :=
        eq_zero_of_isPD_trace_mul_psd_re_zero (isPD_one _) hsq (by rw [Matrix.one_mul]; exact hz)
      have hL1_0 : L 1 = 0 := by
        ext a b
        by_contra hne
        have hcol : L 1 *ᵥ Pi.single b 1 ≠ 0 := by
          intro hcol0
          have h1 := congrFun hcol0 a
          have h2 : L 1 a b = 0 := by simpa [mulVec_single_one] using h1
          exact hne h2
        have hq := vecQuad_conj (L 1)ᴴ (1 : Matrix (Fin S.card) (Fin S.card) ℂ) (Pi.single b 1)
        rw [Matrix.mul_one, conjTranspose_conjTranspose, hL1_psd.1.eq, hsq0, vecQuad_zero] at hq
        have hpos := (isPD_one _).2 (L 1 *ᵥ Pi.single b 1) hcol
        rw [← hq] at hpos; simp at hpos
      have htr1 := (hL_valid 1).2
      rw [hL1_0, trace_zero] at htr1; exact zero_ne_one htr1
  refine ⟨S.card, L, hS_pos, hS_le, hL_nonorth, hL₀_pd, ?_, hL_sum_pd, hL_conv, ?_⟩
  · intro hK1_pd
    have hKR1_pd : IsPD (KR 1) := by
      refine ⟨(hKR_valid 1).1.1, fun v hv => ?_⟩
      have hKR1_eq : KR 1 = Uᴴ * K 1 * (Uᴴ)ᴴ := by dsimp [KR, rotateCatalyst]; simp
      rw [hKR1_eq, vecQuad_conj, conjTranspose_conjTranspose]
      apply hK1_pd.2 (U *ᵥ v)
      intro hz; apply hv
      calc
        v = (Uᴴ * U) *ᵥ v := by rw [hU_star, one_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ v) := (mulVec_mulVec v Uᴴ U).symm
        _ = 0 := by rw [hz, mulVec_zero]
    have hM1_pd : IsPD M₁ := isPD_coordEmbed_compress S hKR1_pd
    refine ⟨hL1_psd.1, fun v hv => ?_⟩
    change 0 < (vecQuad (((t₁⁻¹ : ℝ) : ℂ) • M₁) v).re
    rw [vecQuad_smul_real]
    exact mul_pos (inv_pos.mpr ht₁_pos) (hM1_pd.2 v hv)
  · intro hcomm
    have hKR_comm : KR 0 * KR 1 = KR 1 * KR 0 := by
      dsimp [KR, rotateCatalyst]
      calc
        (Uᴴ * K 0 * U) * (Uᴴ * K 1 * U)
            = Uᴴ * (K 0 * (U * Uᴴ) * K 1) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * (K 0 * K 1) * U := by rw [hU_mul, Matrix.mul_one]
        _ = Uᴴ * (K 1 * K 0) * U := by rw [hcomm]
        _ = Uᴴ * (K 1 * (U * Uᴴ) * K 0) * U := by rw [hU_mul, Matrix.mul_one]
        _ = (Uᴴ * K 1 * U) * (Uᴴ * K 0 * U) := by simp [Matrix.mul_assoc]
    -- Since `KR 0 = diag(eig₀)` and `S = {j | 0 < eig₀ j}`, `KR 0 * KR 1 = KR 1 * KR 0` implies `P * KR 1 = KR 1 * P`!
    have hP_KR1 : P * KR 1 = KR 1 * P := by
      ext i j
      dsimp [P, coordProj]
      rw [diagonal_mul, mul_diagonal]
      have hij := congrFun (congrFun hKR_comm i) j
      rw [hKR0_diag, diagonal_mul, mul_diagonal] at hij
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hi, hj]
      · have hei : 0 < eig₀ i := (Finset.mem_filter.mp hi).2
        have hnotj : ¬(0 < eig₀ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
        have hej : eig₀ j = 0 := le_antisymm (not_lt.mp hnotj) (heig_nn j)
        rw [hej, Complex.ofReal_zero, mul_zero] at hij
        have hne : (eig₀ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hei)
        have h0 : KR 1 i j = 0 := (mul_eq_zero.mp hij).resolve_left hne
        simp [hi, hj, h0]
      · have hnoti : ¬(0 < eig₀ i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        have hei : eig₀ i = 0 := le_antisymm (not_lt.mp hnoti) (heig_nn i)
        have hej : 0 < eig₀ j := (Finset.mem_filter.mp hj).2
        rw [hei, Complex.ofReal_zero, zero_mul] at hij
        have hne : (eig₀ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hej)
        have h0 : KR 1 i j = 0 := (mul_eq_zero.mp hij.symm).resolve_right hne
        simp [hi, hj, h0]
      · simp [hi, hj]
    change L₀ * (((t₁⁻¹ : ℝ) : ℂ) • M₁) = (((t₁⁻¹ : ℝ) : ℂ) • M₁) * L₀
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    dsimp [L₀, M₁]
    have hPKR0 : P * KR 0 = KR 0 := hKR0_supp.1
    have hKR0P : KR 0 * P = KR 0 := hKR0_supp.2.1
    have hWW_P : W * Wᴴ = P := coordEmbed_mul_conjTranspose S
    have hPW : Wᴴ * P = Wᴴ := by
      calc
        Wᴴ * P = Wᴴ * (W * Wᴴ) := by rw [hWW_P]
        _ = (Wᴴ * W) * Wᴴ := by simp [Matrix.mul_assoc]
        _ = Wᴴ := by rw [hWW, Matrix.one_mul]
    calc
      (Wᴴ * KR 0 * W) * (Wᴴ * KR 1 * W)
          = Wᴴ * ((KR 0 * P) * KR 1) * W := by rw [← hWW_P]; simp [Matrix.mul_assoc]
      _ = Wᴴ * (KR 0 * KR 1) * W := by rw [hKR0P]
      _ = Wᴴ * (KR 1 * KR 0) * W := by rw [hKR_comm]
      _ = Wᴴ * (KR 1 * (P * KR 0)) * W := by rw [hPKR0]
      _ = Wᴴ * ((KR 1 * P) * KR 0) * W := by simp [Matrix.mul_assoc]
      _ = Wᴴ * ((P * KR 1) * KR 0) * W := by rw [hP_KR1]
      _ = (Wᴴ * P) * KR 1 * (P * KR 0) * W := by rw [hPKR0]; simp [Matrix.mul_assoc]
      _ = Wᴴ * KR 1 * (W * Wᴴ) * KR 0 * W := by rw [hPW, hWW_P]; simp [Matrix.mul_assoc]
      _ = (Wᴴ * KR 1 * W) * (Wᴴ * KR 0 * W) := by simp [Matrix.mul_assoc]

/-- Swap rows `0 ↔ 1` of a binary experiment. -/
def swapBinaryExp {d : ℕ} (E : Experiment 2 d) : Experiment 2 d :=
  ![E 1, E 0]

/-- **Two-Step Non-Orthogonal Catalyst Support Compression Theorem (`support compression`)**:
    On any faithful binary input `X` and valid target `Y`, any pairwise non-orthogonal catalyst
    `K : Experiment 2 d_c` (`IsPairwiseNonOrthogonal K`, allowing distinct or singular supports!)
    enabling `ExactConvertible (X ⊗ₑ K) (Y ⊗ₑ K)` can be compressed into a **faithful** (full-rank,
    same-support) catalyst `L : Experiment 2 d'_c` of dimension `0 < d'_c ≤ d_c` enabling
    `ExactConvertible (X ⊗ₑ L) (Y ⊗ₑ L)`, while preserving commutativity (`K 0 * K 1 = K 1 * K 0 →
    L 0 * L 1 = L 1 * L 0`)! -/
theorem compress_nonorthogonal_catalyst_to_faithful {d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_c}
    (hX : IsFaithfulExperiment X) (hY : IsValidExperiment Y)
    (hK : IsPairwiseNonOrthogonal K)
    (hconv : ExactConvertible (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ∃ (d'_c : ℕ) (L : Experiment 2 d'_c),
      0 < d'_c ∧ d'_c ≤ d_c ∧
      IsFaithfulExperiment L ∧
      ExactConvertible (X ⊗ₑ L) (Y ⊗ₑ L) ∧
      (K 0 * K 1 = K 1 * K 0 → L 0 * L 1 = L 1 * L 0) := by
  -- Step 1: Compress onto `supp(K 0 + K 1)`
  obtain ⟨d₁_c, K₁, _, hd₁_le, hK₁_no, hK₁_sum, hK₁_conv, hK₁_comm⟩ :=
    compress_catalyst_to_joint_pd hX hK hconv
  -- Step 2: Compress onto `supp(K₁ 0)` so that row `0` becomes `IsPD`
  obtain ⟨d₂_c, K₂, _, hd₂_le, hK₂_no, hK₂_0_pd, _, hK₂_sum, hK₂_conv, hK₂_comm⟩ :=
    compress_catalyst_row0_to_pd hX (fun l => (hY l).2) hK₁_no hK₁_sum hK₁_conv
  -- Step 3: Swap rows `0 ↔ 1`, compress onto `supp(K₂ 1)` while preserving `IsPD (K₂ 0)`, and swap back!
  have hX_sw : IsFaithfulExperiment (swapBinaryExp X) := fun i => by
    fin_cases i <;> [exact hX 1; exact hX 0]
  have hY_sw : ∀ l : Fin 2, Matrix.trace (swapBinaryExp Y l) = 1 := fun l => by
    fin_cases l <;> [exact (hY 1).2; exact (hY 0).2]
  have hK₂_sw_no : IsPairwiseNonOrthogonal (swapBinaryExp K₂) := by
    refine ⟨hK₂_no.1, fun i => by fin_cases i <;> [exact hK₂_no.2.1 1; exact hK₂_no.2.1 0],
      fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact hK₂_no.2.2 1 1
    · exact hK₂_no.2.2 1 0
    · exact hK₂_no.2.2 0 1
    · exact hK₂_no.2.2 0 0
  have hK₂_sw_sum : IsPD (swapBinaryExp K₂ 0 + swapBinaryExp K₂ 1) := by
    change IsPD (K₂ 1 + K₂ 0)
    rw [add_comm]; exact hK₂_sum
  have hK₂_sw_conv : ExactConvertible (swapBinaryExp X ⊗ₑ swapBinaryExp K₂)
      (swapBinaryExp Y ⊗ₑ swapBinaryExp K₂) := by
    rcases hK₂_conv with ⟨Φ, hΦ⟩
    exact ⟨Φ, fun i => by fin_cases i <;> [exact hΦ 1; exact hΦ 0]⟩
  obtain ⟨d'_c, L_sw, hd'_pos, hd'_le, hLsw_no, hLsw_0_pd, hLsw_1_pd, _, hLsw_conv, hLsw_comm⟩ :=
    compress_catalyst_row0_to_pd hX_sw hY_sw hK₂_sw_no hK₂_sw_sum hK₂_sw_conv
  let L := swapBinaryExp L_sw
  have hL_faith : IsFaithfulExperiment L := by
    intro i
    fin_cases i
    · exact ⟨hLsw_1_pd hK₂_0_pd, (hLsw_no.2.1 1).2⟩
    · exact ⟨hLsw_0_pd, (hLsw_no.2.1 0).2⟩
  have hL_conv : ExactConvertible (X ⊗ₑ L) (Y ⊗ₑ L) := by
    rcases hLsw_conv with ⟨Ψ, hΨ⟩
    exact ⟨Ψ, fun i => by fin_cases i <;> [exact hΨ 1; exact hΨ 0]⟩
  refine ⟨d'_c, L, hd'_pos, le_trans hd'_le (le_trans hd₂_le hd₁_le), hL_faith, hL_conv, ?_⟩
  intro hcomm
  have hc₂ : K₂ 0 * K₂ 1 = K₂ 1 * K₂ 0 := hK₂_comm (hK₁_comm hcomm)
  have hc_sw : swapBinaryExp K₂ 0 * swapBinaryExp K₂ 1 =
      swapBinaryExp K₂ 1 * swapBinaryExp K₂ 0 := hc₂.symm
  exact (hLsw_comm hc_sw).symm

end QuantumCat
