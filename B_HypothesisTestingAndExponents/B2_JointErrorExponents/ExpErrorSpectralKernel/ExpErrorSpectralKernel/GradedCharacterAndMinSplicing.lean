module

public import ExpErrorSpectralKernel.SignedReconstructionDuality

/-!
# Graded Symmetric-Power Rank-One Characters and Tensor–Direct-Sum Minimum-Ratio Splicing

This module formalizes the graded-algebraic character factorization theorem and the multi-ratio
tensor–direct-sum minimum-splicing theorem underlying the harmonic-operator-kernel signed reconstruction
characterization:

1. **Symmetric-Square Graded Multiplication & Matrix-Unit Exchange Identity**:
   - Constructs the explicit symmetrization projection `symTwoProj d` on `ℂ^d ⊗ ℂ^d` (`Fin (d * d)`)
     and the symmetric-square graded product `symTwoProd A B = P_sym (A ⊗ B) P_sym`, proving both
     graded commutativity `symTwoProd A B = symTwoProd B A` and the matrix-unit column-exchange
     identity `symTwoProd (matUnit i j) (matUnit k l) = symTwoProd (matUnit i l) (matUnit k j)`.
2. **Theorem C (Rank-One Factorization of Graded Matrix-Unit Characters & `m`-Fold Tensor Induction)**:
   - Proves that for any dimension `d` and any `ℂ`-linear functional `χ : M_d(ℂ) →ₗ[ℂ] ℂ`, its
     matrix-unit coefficients `C_{i j} = χ(E_{i j})` satisfy the graded exchange relation
     `∀ i j k l : Fin d, C_{i j} * C_{k l} = C_{i l} * C_{k j}` **if and only if** there exist
     vectors `u, v ∈ ℂ^d` such that `∀ K ∈ M_d(ℂ), χ(K) = ⟨u, K v⟩`;
   - Inductively extends this rank-one character to arbitrary `m`-fold Kronecker tensor products:
     `∏_{r : Fin m} χ(K_r) = ∏_{r : Fin m} ⟨u, K_r v⟩ = ⟨u^{⊗ m}, (K_0 ⊗ ⋯ ⊗ K_{m-1}) v^{⊗ m}⟩`.
3. **Theorem D (Tensor–Direct-Sum Minimum-Ratio Single-Object Splicing Theorem)**:
   - For any nonempty finite index set `ι` (`[Fintype ι] [DecidableEq ι] [Nonempty ι]`) and any
     strictly positive spectral-top system `S : SpectralTopSystem Obj` satisfying
     `r(A ⊕ B) = max(r(A), r(B))` and `r(A ⊗ B) = r(A) * r(B)`, defines the composite objects
     `U = ⨂_{j ∈ ι} U_j` and `V = ⨁_{j ∈ ι} (V_j ⊗ ⨂_{i ≠ j} U_i)` and proves the exact identity
     `r(U) / r(V) = min_{j ∈ ι} (r(U_j) / r(V_j))`, establishing that simultaneous strict comparison
     `∀ j ∈ ι, r(U_j) / r(V_j) > 1` is **equivalent** to the single spliced comparison
     `r(U) / r(V) > 1`;
   - Instantiates `SpectralTopSystem` concretely on positive-definite diagonal spectral-kernel matrix
     pairs equipped with the genuine operator norm `operatorPencilRadius` from
     `SignedReconstructionDuality.lean`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExpErrorSpectralKernel

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Symmetric-Square Graded Product and Matrix-Unit Column-Exchange Identity -/

/-- Tensor-factor swap permutation matrix `F` on `Fin (d * d)` (`F (e_a ⊗ e_b) = e_b ⊗ e_a`). -/
def swapMat (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.of fun p q =>
    if p = finProdFinEquiv ((finProdFinEquiv.symm q).2, (finProdFinEquiv.symm q).1) then 1 else 0

/-- Symmetrization projection `P_sym = (1 / 2) (I + F)` onto `Sym²(ℂ^d)`. -/
def symTwoProj (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((1 : ℂ) / 2) • (1 + swapMat d)

/-- Degree-(1, 1) → 2 graded product `A ⊙ B = P_sym (A ⊗ B) P_sym` on `End(Sym²(ℂ^d))`. -/
def symTwoProd {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  symTwoProj d * (A ⊗ₘ B) * symTwoProj d

lemma one_add_swapMat_mul_apply {d : ℕ} (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (p q : Fin (d * d)) :
    ((1 + swapMat d) * M) p q =
      M p q + M (finProdFinEquiv ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm p).1)) q := by
  let p_swap := finProdFinEquiv ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm p).1)
  have hswap_iff : ∀ r : Fin (d * d),
      (p = finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm r).1)) ↔
        r = p_swap := by
    intro r
    constructor
    · intro h
      apply finProdFinEquiv.symm.injective
      have h1 := congrArg finProdFinEquiv.symm h
      simp only [Equiv.symm_apply_apply] at h1
      dsimp [p_swap]
      rw [Equiv.symm_apply_apply, h1]
    · rintro rfl
      dsimp [p_swap]
      rw [Equiv.symm_apply_apply]
      exact (Equiv.apply_symm_apply finProdFinEquiv p).symm
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply]
  simp_rw [hswap_iff]
  rw [Finset.sum_eq_single p_swap]
  · simp only [↓reduceIte, one_mul]; rfl
  · intro r _ hr; simp only [hr, ↓reduceIte, zero_mul]
  · intro hp; exact False.elim (hp (Finset.mem_univ p_swap))

lemma mul_one_add_swapMat_apply {d : ℕ} (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (p q : Fin (d * d)) :
    (M * (1 + swapMat d)) p q =
      M p q + M p (finProdFinEquiv ((finProdFinEquiv.symm q).2, (finProdFinEquiv.symm q).1)) := by
  let q_swap := finProdFinEquiv ((finProdFinEquiv.symm q).2, (finProdFinEquiv.symm q).1)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single q_swap]
  · change M p q_swap * (if q_swap = q_swap then 1 else 0) = M p q_swap
    simp only [↓reduceIte, mul_one]
  · intro r _ hr
    change M p r * (if r = q_swap then 1 else 0) = 0
    simp only [hr, ↓reduceIte, mul_zero]
  · intro hq; exact False.elim (hq (Finset.mem_univ q_swap))

/-- Symmetric-square graded multiplication is commutative: `A ⊙ B = B ⊙ A`. -/
theorem symTwoProd_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    symTwoProd A B = symTwoProd B A := by
  unfold symTwoProd symTwoProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ext p q
  rw [mul_one_add_swapMat_apply, mul_one_add_swapMat_apply,
      one_add_swapMat_mul_apply, one_add_swapMat_mul_apply,
      one_add_swapMat_mul_apply, one_add_swapMat_mul_apply]
  simp only [matTensor_apply, Equiv.symm_apply_apply]
  ring

/-- **Matrix-Unit Symmetric-Square Column-Exchange Identity**:
    In the graded symmetric-power endomorphism algebra, `E_{i j} ⊙ E_{k l} = E_{i l} ⊙ E_{k j}`! -/
theorem symTwoProd_matUnit_swap_cols {d : ℕ} (i j k l : Fin d) :
    symTwoProd (matUnit i j) (matUnit k l) = symTwoProd (matUnit i l) (matUnit k j) := by
  unfold symTwoProd symTwoProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ext p q
  rw [mul_one_add_swapMat_apply, mul_one_add_swapMat_apply,
      one_add_swapMat_mul_apply, one_add_swapMat_mul_apply,
      one_add_swapMat_mul_apply, one_add_swapMat_mul_apply]
  simp only [matTensor_apply, Equiv.symm_apply_apply, matUnit_apply]
  let a := (finProdFinEquiv.symm p).1
  let b := (finProdFinEquiv.symm p).2
  let a' := (finProdFinEquiv.symm q).1
  let b' := (finProdFinEquiv.symm q).2
  change
    ((if a = i ∧ a' = j then (1 : ℂ) else 0) * (if b = k ∧ b' = l then 1 else 0) +
      (if b = i ∧ a' = j then 1 else 0) * (if a = k ∧ b' = l then 1 else 0)) +
    ((if a = i ∧ b' = j then 1 else 0) * (if b = k ∧ a' = l then 1 else 0) +
      (if b = i ∧ b' = j then 1 else 0) * (if a = k ∧ a' = l then 1 else 0)) =
    ((if a = i ∧ a' = l then 1 else 0) * (if b = k ∧ b' = j then 1 else 0) +
      (if b = i ∧ a' = l then 1 else 0) * (if a = k ∧ b' = j then 1 else 0)) +
    ((if a = i ∧ b' = l then 1 else 0) * (if b = k ∧ a' = j then 1 else 0) +
      (if b = i ∧ b' = l then 1 else 0) * (if a = k ∧ a' = j then 1 else 0))
  have hsplit : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S],
      (if P ∧ Q then (1 : ℂ) else 0) * (if R ∧ S then 1 else 0) =
        (if P then 1 else 0) * (if Q then 1 else 0) *
        (if R then 1 else 0) * (if S then 1 else 0) := by
    intro P Q R S _ _ _ _
    by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
      simp [hP, hQ, hR, hS]
  simp only [hsplit]
  ring

/-! ## 2. Theorem C: Rank-One Factorization of Graded Matrix-Unit Characters & `m`-Fold Extension -/

lemma matrix_eq_sum_matUnit {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) :
    K = ∑ i : Fin d, ∑ j : Fin d, K i j • matUnit i j := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [Ne.symm hjc]
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  · intro i _ hir
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hir]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

lemma linear_apply_eq_sum_matUnit {d : ℕ}
    (χ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) (K : Matrix (Fin d) (Fin d) ℂ) :
    χ K = ∑ i : Fin d, ∑ j : Fin d, K i j * χ (matUnit i j) := by
  conv_lhs => rw [matrix_eq_sum_matUnit K]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [χ.map_smul, smul_eq_mul]

lemma vecInner_matUnit_mulVec {d : ℕ} (u v : Fin d → ℂ) (i j : Fin d) :
    vecInner u (matUnit i j *ᵥ v) = star (u i) * v j := by
  unfold vecInner
  rw [Finset.sum_eq_single i]
  · congr 1
    simp only [mulVec, dotProduct, matUnit_apply, true_and]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj; simp [hcj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro r _ hri
    have h0 : (matUnit i j *ᵥ v) r = 0 := by
      simp [mulVec, dotProduct, matUnit_apply, hri]
    rw [h0, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma vecInner_mulVec_expand {d : ℕ} (u v : Fin d → ℂ) (K : Matrix (Fin d) (Fin d) ℂ) :
    vecInner u (K *ᵥ v) = ∑ i : Fin d, ∑ j : Fin d, K i j * (star (u i) * v j) := by
  unfold vecInner
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem C (Rank-One Factorization of Commutative Symmetric-Power Matrix-Unit Characters)**:
    For any dimension `d` (in particular `d ≥ 1`) and any `ℂ`-linear functional
    `χ : M_d(ℂ) →ₗ[ℂ] ℂ`, its matrix-unit coefficients `C_{i j} = χ(E_{i j})` satisfy the
    symmetric-power graded exchange relation `∀ i j k l : Fin d, C_{i j} C_{k l} = C_{i l} C_{k j}`
    **if and only if** there exist vectors `u, v ∈ ℂ^d` such that for every matrix `K ∈ M_d(ℂ)`,
    `χ(K) = ⟨u, K v⟩`! -/
theorem graded_matrix_unit_character_rank_one_iff {d : ℕ}
    (χ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) :
    let C : Fin d → Fin d → ℂ := fun i j => χ (matUnit i j)
    (∀ i j k l : Fin d, C i j * C k l = C i l * C k j) ↔
    (∃ u v : Fin d → ℂ, ∀ K : Matrix (Fin d) (Fin d) ℂ, χ K = vecInner u (K *ᵥ v)) := by
  intro C
  constructor
  · intro hcomm
    by_cases hall0 : ∀ i j : Fin d, C i j = 0
    · refine ⟨0, 0, fun K => ?_⟩
      rw [linear_apply_eq_sum_matUnit, vecInner_zero_left]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        change K i j * C i j = 0
        rw [hall0 i j, mul_zero]
    · push Not at hall0
      rcases hall0 with ⟨i₀, j₀, hne⟩
      let u : Fin d → ℂ := fun i => star (C i j₀)
      let v : Fin d → ℂ := fun j => C i₀ j / C i₀ j₀
      have hC_factor : ∀ i j : Fin d, C i j = star (u i) * v j := by
        intro i j
        change C i j = star (star (C i j₀)) * (C i₀ j / C i₀ j₀)
        rw [star_star]
        have hrel := hcomm i j i₀ j₀
        calc
          C i j = (C i j * C i₀ j₀) / C i₀ j₀ := (mul_div_cancel_right₀ (C i j) hne).symm
          _ = (C i j₀ * C i₀ j) / C i₀ j₀ := by rw [hrel]
          _ = C i j₀ * (C i₀ j / C i₀ j₀) := mul_div_assoc _ _ _
      refine ⟨u, v, fun K => ?_⟩
      rw [linear_apply_eq_sum_matUnit, vecInner_mulVec_expand]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change K i j * C i j = K i j * (star (u i) * v j)
      rw [hC_factor i j]
  · rintro ⟨u, v, hχ⟩
    intro i j k l
    have hC : ∀ a b : Fin d, C a b = star (u a) * v b := by
      intro a b
      change χ (matUnit a b) = _
      rw [hχ (matUnit a b), vecInner_matUnit_mulVec]
    rw [hC i j, hC k l, hC i l, hC k j]
    ring

/--Corollary connecting `symTwoProd` directly to Theorem C: any linear functional `χ` on `M_d(ℂ)`
   extending multiplicatively to `End(Sym²(ℂ^d))` via `χ₂(A ⊙ B) = χ(A) χ(B)` automatically factors
   as a rank-one vector functional `χ(K) = ⟨u, K v⟩`! -/
theorem rank_one_character_of_symTwoProd_multiplicative {d : ℕ}
    (χ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ)
    (χ₂ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ → ℂ)
    (hmult : ∀ A B : Matrix (Fin d) (Fin d) ℂ, χ₂ (symTwoProd A B) = χ A * χ B) :
    ∃ u v : Fin d → ℂ, ∀ K : Matrix (Fin d) (Fin d) ℂ, χ K = vecInner u (K *ᵥ v) := by
  apply (graded_matrix_unit_character_rank_one_iff χ).mp
  intro i j k l
  rw [← hmult (matUnit i j) (matUnit k l),
      symTwoProd_matUnit_swap_cols i j k l,
      hmult (matUnit i l) (matUnit k j)]

/-! ### Inductive `m`-Fold Tensor-Power Character Extension -/

/-- `m`-fold vector tensor power `u^{⊗ m} ∈ ℂ^{d^m}`. -/
def vecTensorPow {d : ℕ} (u : Fin d → ℂ) : (m : ℕ) → (Fin (d ^ m) → ℂ)
  | 0 => fun _ => 1
  | m + 1 => vecTensor (vecTensorPow u m) u

/-- `m`-fold heterogeneous Kronecker tensor product `K_0 ⊗ₘ ⋯ ⊗ₘ K_{m - 1}` on `ℂ^{d^m}`. -/
def matTensorTuple {d : ℕ} :
    {m : ℕ} → (Fin m → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin (d ^ m)) (Fin (d ^ m)) ℂ
  | 0, _ => 1
  | m + 1, K => matTensorTuple (Fin.init K) ⊗ₘ K (Fin.last m)

lemma matTensor_mulVec_vecTensor {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (x : Fin d₁ → ℂ) (y : Fin d₂ → ℂ) :
    (A ⊗ₘ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  ext p
  simp only [mulVec, dotProduct, matTensor_apply, vecTensor]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma vecInner_vecTensor {d₁ d₂ : ℕ}
    (u₁ w₁ : Fin d₁ → ℂ) (u₂ w₂ : Fin d₂ → ℂ) :
    vecInner (vecTensor u₁ u₂) (vecTensor w₁ w₂) = vecInner u₁ w₁ * vecInner u₂ w₂ := by
  unfold vecInner vecTensor
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul]
  ring

/-- **Inductive `m`-Fold Tensor-Product Rank-One Character Identity**:
    For every `m : ℕ`, vectors `u, v ∈ ℂ^d`, and matrices `K_0, ..., K_{m-1} ∈ M_d(ℂ)`,
    `⟨u^{⊗ m}, (K_0 ⊗ ⋯ ⊗ K_{m-1}) v^{⊗ m}⟩ = ∏_{r : Fin m} ⟨u, K_r v⟩`! -/
theorem vecInner_vecTensorPow_matTensorTuple {d : ℕ} (u v : Fin d → ℂ) :
    ∀ {m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ),
      vecInner (vecTensorPow u m) (matTensorTuple K *ᵥ vecTensorPow v m) =
        ∏ r : Fin m, vecInner u (K r *ᵥ v)
  | 0, _ => by
    change vecInner (fun _ : Fin 1 => (1 : ℂ)) ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ fun _ => 1) = 1
    simp [vecInner]
  | m + 1, K => by
    change vecInner (vecTensor (vecTensorPow u m) u)
        ((matTensorTuple (Fin.init K) ⊗ₘ K (Fin.last m)) *ᵥ vecTensor (vecTensorPow v m) v) =
      ∏ r : Fin (m + 1), vecInner u (K r *ᵥ v)
    rw [matTensor_mulVec_vecTensor, vecInner_vecTensor,
        vecInner_vecTensorPow_matTensorTuple u v (Fin.init K),
        Fin.prod_univ_castSucc]
    rfl

lemma vecInner_vecTensorPow_matTensorPow {d : ℕ} (u v : Fin d → ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ∀ m : ℕ,
      vecInner (vecTensorPow u m) (matTensorPow M m *ᵥ vecTensorPow v m) =
        (vecInner u (M *ᵥ v)) ^ m
  | 0 => by
    change vecInner (fun _ : Fin 1 => (1 : ℂ)) ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ fun _ => 1) = 1
    simp [vecInner]
  | n + 1 => by
    change vecInner (vecTensor (vecTensorPow u n) u)
      ((matTensorPow M n ⊗ₘ M) *ᵥ vecTensor (vecTensorPow v n) v) = _
    rw [matTensor_mulVec_vecTensor, vecInner_vecTensor,
        vecInner_vecTensorPow_matTensorPow u v M n, pow_succ]

/-- `m`-fold graded character extension: if `χ(K) = ⟨u, K v⟩` on `M_d(ℂ)`, then
    `∏_{r : Fin m} χ(K_r) = ∏_{r : Fin m} ⟨u, K_r v⟩ = ⟨u^{⊗ m}, (K_0 ⊗ ⋯ ⊗ K_{m-1}) v^{⊗ m}⟩`,
    and for uniform tensor powers `χ(K)^m = ⟨u^{⊗ m}, K^{⊗ m} v^{⊗ m}⟩`. -/
theorem graded_character_tensorTuple_and_power {d : ℕ}
    (χ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) {u v : Fin d → ℂ}
    (hχ : ∀ K : Matrix (Fin d) (Fin d) ℂ, χ K = vecInner u (K *ᵥ v))
    (m : ℕ) (K : Fin m → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (∏ r : Fin m, χ (K r)) =
      vecInner (vecTensorPow u m) (matTensorTuple K *ᵥ vecTensorPow v m) ∧
    (χ M) ^ m =
      vecInner (vecTensorPow u m) (matTensorPow M m *ᵥ vecTensorPow v m) := by
  refine ⟨?_, ?_⟩
  · rw [vecInner_vecTensorPow_matTensorTuple]
    refine Finset.prod_congr rfl fun r _ => hχ (K r)
  · rw [vecInner_vecTensorPow_matTensorPow, hχ M]

/-! ## 3. Theorem D: Tensor–Direct-Sum Minimum-Ratio Single-Object Splicing Theorem -/

/-- A positive spectral-top algebraic system `(Obj, unit, ⊕, ⊗, r)` where `r > 0` takes maxima
    under direct sums (`r(A ⊕ B) = max(r(A), r(B))`) and multiplies under tensor products
    (`r(A ⊗ B) = r(A) r(B)`), with `r(unit) = 1`. -/
structure SpectralTopSystem (Obj : Type*) where
  unit : Obj
  dsum : Obj → Obj → Obj
  tensor : Obj → Obj → Obj
  r : Obj → ℝ
  r_pos : ∀ X : Obj, 0 < r X
  r_unit : r unit = 1
  r_dsum : ∀ A B : Obj, r (dsum A B) = max (r A) (r B)
  r_tensor : ∀ A B : Obj, r (tensor A B) = r A * r B

/-- Canonical duplicate-free enumeration list of a finite index type `ι`. -/
def enumList (ι : Type*) [Fintype ι] : List ι :=
  (List.finRange (Fintype.card ι)).map (Fintype.equivFin ι).symm

lemma enumList_nodup (ι : Type*) [Fintype ι] : (enumList ι).Nodup :=
  (List.nodup_finRange (Fintype.card ι)).map (Fintype.equivFin ι).symm.injective

lemma mem_enumList (ι : Type*) [Fintype ι] (j : ι) : j ∈ enumList ι := by
  unfold enumList
  rw [List.mem_map]
  exact ⟨Fintype.equivFin ι j, List.mem_finRange _, by simp⟩

lemma enumList_ne_nil (ι : Type*) [Fintype ι] [Nonempty ι] : enumList ι ≠ [] := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  intro h
  have hm := mem_enumList ι j₀
  rw [h] at hm
  simp at hm

lemma enumList_toFinset {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (enumList ι).toFinset = (Finset.univ : Finset ι) := by
  ext j
  simp [mem_enumList]

/-- Folded tensor product over a list of indices. -/
def SpectralTopSystem.listTensor {Obj ι : Type*} (S : SpectralTopSystem Obj) :
    List ι → (ι → Obj) → Obj
  | [], _ => S.unit
  | i :: is, X => S.tensor (X i) (S.listTensor is X)

lemma SpectralTopSystem.r_listTensor {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [DecidableEq ι] :
    ∀ {l : List ι} (_hl : l.Nodup) (X : ι → Obj),
      S.r (S.listTensor l X) = ∏ i ∈ l.toFinset, S.r (X i)
  | [], _, X => by
    change S.r S.unit = ∏ i ∈ (∅ : Finset ι), S.r (X i)
    simp [S.r_unit]
  | i :: is, hl, X => by
    rcases List.nodup_cons.mp hl with ⟨hi_not_mem, his_nodup⟩
    have hi_not_fin : i ∉ is.toFinset := by simpa using hi_not_mem
    change S.r (S.tensor (X i) (S.listTensor is X)) = _
    rw [S.r_tensor, S.r_listTensor his_nodup X, List.toFinset_cons,
        Finset.prod_insert hi_not_fin]

/-- Folded nonempty direct sum over a nonempty list of indices. -/
def SpectralTopSystem.listDirectSum {Obj ι : Type*} (S : SpectralTopSystem Obj) :
    (l : List ι) → l ≠ [] → (ι → Obj) → Obj
  | [], h, _ => False.elim (h rfl)
  | [j], _, W => W j
  | j :: k :: ks, _, W =>
      S.dsum (W j) (S.listDirectSum (k :: ks) (List.cons_ne_nil k ks) W)

lemma SpectralTopSystem.r_listDirectSum {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [DecidableEq ι] :
    ∀ (l : List ι) (hl : l ≠ []) (W : ι → Obj),
      ∃ hne : l.toFinset.Nonempty,
        S.r (S.listDirectSum l hl W) = Finset.sup' l.toFinset hne (fun j => S.r (W j))
  | [], hl, _ => False.elim (hl rfl)
  | [j], _, W => by
    refine ⟨⟨j, by simp⟩, ?_⟩
    change S.r (W j) = _
    simp
  | j :: k :: ks, _, W => by
    obtain ⟨hne_tail, ih⟩ := S.r_listDirectSum (k :: ks) (List.cons_ne_nil k ks) W
    have hne_cons : (j :: k :: ks).toFinset.Nonempty := ⟨j, by simp⟩
    refine ⟨hne_cons, ?_⟩
    change S.r (S.dsum (W j) (S.listDirectSum (k :: ks) (List.cons_ne_nil k ks) W)) = _
    rw [S.r_dsum, ih]
    have htf : (j :: k :: ks).toFinset = insert j (k :: ks).toFinset := List.toFinset_cons
    have hsup : Finset.sup' (j :: k :: ks).toFinset hne_cons (fun x => S.r (W x)) =
        S.r (W j) ⊔ Finset.sup' (k :: ks).toFinset hne_tail (fun x => S.r (W x)) := by
      have hcongr : Finset.sup' (j :: k :: ks).toFinset hne_cons (fun x => S.r (W x)) =
          Finset.sup' (insert j (k :: ks).toFinset) (htf ▸ hne_cons) (fun x => S.r (W x)) := by
        congr 1
      rw [hcongr]
      exact Finset.sup'_insert hne_tail (fun x => S.r (W x))
    rw [hsup]

/-- Finite indexed tensor product `⨂_{i ∈ s} X_i`. -/
def SpectralTopSystem.indexedTensor {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (X : ι → Obj) : Obj :=
  S.listTensor ((enumList ι).filter (· ∈ s)) X

lemma SpectralTopSystem.r_indexedTensor {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (X : ι → Obj) :
    S.r (S.indexedTensor s X) = ∏ i ∈ s, S.r (X i) := by
  unfold indexedTensor
  have hnodup : ((enumList ι).filter (· ∈ s)).Nodup :=
    (enumList_nodup ι).filter _
  rw [S.r_listTensor hnodup X]
  have hset : ((enumList ι).filter (· ∈ s)).toFinset = s := by
    ext i
    simp [mem_enumList]
  rw [hset]

/-- Nonempty finite indexed direct sum `⨁_{j ∈ ι} W_j`. -/
def SpectralTopSystem.indexedDirectSum {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Obj) : Obj :=
  S.listDirectSum (enumList ι) (enumList_ne_nil ι) W

lemma SpectralTopSystem.r_indexedDirectSum {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : ι → Obj) :
    S.r (S.indexedDirectSum W) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j => S.r (W j)) := by
  unfold indexedDirectSum
  obtain ⟨hne, heq⟩ := S.r_listDirectSum (enumList ι) (enumList_ne_nil ι) W
  rw [heq]
  have hset : (enumList ι).toFinset = Finset.univ := enumList_toFinset
  congr 1

/-- Composite numerator object `U = ⨂_{j ∈ ι} U_j`. -/
def SpectralTopSystem.splicedNumerator {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → Obj) : Obj :=
  S.indexedTensor Finset.univ U

/-- Composite denominator object `V = ⨁_{j ∈ ι} (V_j ⊗ ⨂_{i ≠ j} U_i)`. -/
def SpectralTopSystem.splicedDenominator {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (U V : ι → Obj) : Obj :=
  S.indexedDirectSum fun j => S.tensor (V j) (S.indexedTensor (Finset.univ.erase j) U)

/-- **Theorem D (Tensor–Direct-Sum Minimum-Ratio Single-Object Splicing Theorem)**:
    For any nonempty finite index set `ι` and any positive spectral-top system `S`:
    1. `r(U) / r(V) = min_{j ∈ ι} (r(U_j) / r(V_j))` where `U = ⨂_j U_j` and
       `V = ⨁_j (V_j ⊗ ⨂_{i ≠ j} U_i)`;
    2. Simultaneous strict comparison `∀ j : ι, 1 < r(U_j) / r(V_j)` holds **if and only if**
       the single spliced pair satisfies `1 < r(U) / r(V)`! -/
theorem tensor_directSum_min_ratio_splicing {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : ι → Obj) :
    let U_tot := S.splicedNumerator U
    let V_tot := S.splicedDenominator U V
    S.r U_tot / S.r V_tot =
      Finset.inf' Finset.univ Finset.univ_nonempty (fun j => S.r (U j) / S.r (V j)) ∧
    ((∀ j : ι, 1 < S.r (U j) / S.r (V j)) ↔ 1 < S.r U_tot / S.r V_tot) := by
  intro U_tot V_tot
  let P : ℝ := ∏ i : ι, S.r (U i)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => S.r_pos (U i)
  have hrU : S.r U_tot = P := S.r_indexedTensor Finset.univ U
  have hbranch : ∀ j : ι,
      S.r (S.tensor (V j) (S.indexedTensor (Finset.univ.erase j) U)) =
        P * (S.r (V j) / S.r (U j)) := by
    intro j
    rw [S.r_tensor, S.r_indexedTensor]
    have herase : S.r (U j) * ∏ i ∈ Finset.univ.erase j, S.r (U i) = P :=
      Finset.mul_prod_erase Finset.univ (fun i => S.r (U i)) (Finset.mem_univ j)
    have hUj_ne : S.r (U j) ≠ 0 := ne_of_gt (S.r_pos (U j))
    rw [← herase]
    field_simp [hUj_ne]
  have hrV : S.r V_tot =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j => P * (S.r (V j) / S.r (U j))) := by
    dsimp [V_tot, SpectralTopSystem.splicedDenominator]
    rw [S.r_indexedDirectSum]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => hbranch j
  have hrV_pos : 0 < S.r V_tot := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    rw [hrV]
    have hpos₀ : 0 < P * (S.r (V j₀) / S.r (U j₀)) :=
      mul_pos hP_pos (div_pos (S.r_pos (V j₀)) (S.r_pos (U j₀)))
    exact lt_of_lt_of_le hpos₀
      (Finset.le_sup' (fun j => P * (S.r (V j) / S.r (U j))) (Finset.mem_univ j₀))
  have hratio_eq :
      S.r U_tot / S.r V_tot =
        Finset.inf' Finset.univ Finset.univ_nonempty (fun j => S.r (U j) / S.r (V j)) := by
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro j _
      have hj_le : P * (S.r (V j) / S.r (U j)) ≤ S.r V_tot := by
        rw [hrV]
        exact Finset.le_sup' (fun k => P * (S.r (V k) / S.r (U k))) (Finset.mem_univ j)
      have hUj_pos : 0 < S.r (U j) := S.r_pos (U j)
      have hVj_pos : 0 < S.r (V j) := S.r_pos (V j)
      rw [hrU, div_le_div_iff₀ hrV_pos hVj_pos]
      have h1 : P * S.r (V j) ≤ S.r V_tot * S.r (U j) := by
        have hm := mul_le_mul_of_nonneg_right hj_le (le_of_lt hUj_pos)
        have hlhs : P * (S.r (V j) / S.r (U j)) * S.r (U j) = P * S.r (V j) := by
          have hne : S.r (U j) ≠ 0 := ne_of_gt hUj_pos
          field_simp [hne]
        rwa [hlhs] at hm
      linarith [h1]
    · obtain ⟨j_max, _, hj_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j => P * (S.r (V j) / S.r (U j)))
      have hrV_eq : S.r V_tot = P * (S.r (V j_max) / S.r (U j_max)) := by
        rw [hrV, hj_max]
      have hinf_le :
          Finset.inf' Finset.univ Finset.univ_nonempty (fun j => S.r (U j) / S.r (V j)) ≤
            S.r (U j_max) / S.r (V j_max) :=
        Finset.inf'_le (fun j => S.r (U j) / S.r (V j)) (Finset.mem_univ j_max)
      have hquot : S.r U_tot / S.r V_tot = S.r (U j_max) / S.r (V j_max) := by
        rw [hrU, hrV_eq]
        have hP_ne : P ≠ 0 := ne_of_gt hP_pos
        have hU_ne : S.r (U j_max) ≠ 0 := ne_of_gt (S.r_pos (U j_max))
        have hV_ne : S.r (V j_max) ≠ 0 := ne_of_gt (S.r_pos (V j_max))
        field_simp [hP_ne, hU_ne, hV_ne]
      rw [hquot]
      exact hinf_le
  refine ⟨hratio_eq, ?_⟩
  rw [hratio_eq, Finset.lt_inf'_iff]
  constructor
  · intro hall j _; exact hall j
  · intro hall j; exact hall j (Finset.mem_univ j)

/-! ### Concrete Operator-Algebraic Realization on Positive-Definite Spectral Kernels -/

/-- Concrete positive-definite diagonal spectral-kernel object `(d, m, n)` representing the PD pair
    `M = diag(m), N = diag(n)` on `ℂ^d` (`d ≥ 1`, `m_i > 0`, `n_i > 0`). -/
structure PositiveDiagSpectralKernel where
  d : ℕ
  hd : 0 < d
  m : Fin d → ℝ
  n : Fin d → ℝ
  hm : ∀ i : Fin d, 0 < m i
  hn : ∀ i : Fin d, 0 < n i

lemma PositiveDiagSpectralKernel.isPD_M (X : PositiveDiagSpectralKernel) :
    IsPD (diagonal (fun i => (X.m i : ℂ))) :=
  isPD_diagonal_real X.hm

lemma PositiveDiagSpectralKernel.isPD_N (X : PositiveDiagSpectralKernel) :
    IsPD (diagonal (fun i => (X.n i : ℂ))) :=
  isPD_diagonal_real X.hn

lemma matOpNorm_diagonal_nonneg_real {d : ℕ} (hd : 0 < d)
    {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 ≤ c i) :
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    matOpNorm (diagonal (fun i => (c i : ℂ))) =
      Finset.sup' Finset.univ Finset.univ_nonempty c := by
  intro _
  let C_max := Finset.sup' Finset.univ Finset.univ_nonempty c
  have hC_nn : 0 ≤ C_max :=
    le_trans (hc ⟨0, hd⟩) (Finset.le_sup' c (Finset.mem_univ ⟨0, hd⟩))
  obtain ⟨e₀, he₀⟩ := unitSphere_nonempty hd
  apply le_antisymm
  · refine csSup_le ⟨_, e₀, he₀, rfl⟩ ?_
    rintro t ⟨x, hx, rfl⟩
    have hsq : vecNormSq (diagonal (fun i => (c i : ℂ)) *ᵥ x) ≤ C_max ^ 2 := by
      calc
        vecNormSq (diagonal (fun i => (c i : ℂ)) *ᵥ x)
          = ∑ i : Fin d, (c i) ^ 2 * Complex.normSq (x i) := by
              unfold vecNormSq
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [mulVec_diagonal, map_mul, Complex.normSq_ofReal, sq]
        _ ≤ ∑ i : Fin d, C_max ^ 2 * Complex.normSq (x i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg (x i))
              have hci : c i ≤ C_max := Finset.le_sup' c (Finset.mem_univ i)
              nlinarith [hc i]
        _ = C_max ^ 2 * vecNormSq x := (Finset.mul_sum _ _ _).symm
        _ = C_max ^ 2 := by rw [hx, mul_one]
    calc
      vecNorm (diagonal (fun i => (c i : ℂ)) *ᵥ x)
        = Real.sqrt (vecNormSq (diagonal (fun i => (c i : ℂ)) *ᵥ x)) := rfl
      _ ≤ Real.sqrt (C_max ^ 2) := Real.sqrt_le_sqrt hsq
      _ = C_max := Real.sqrt_sq hC_nn
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
    let x : Fin d → ℂ := Pi.single i_max 1
    have hx_unit : IsUnitVec x := by
      change ∑ j : Fin d, Complex.normSq (x j) = 1
      rw [Finset.sum_eq_single i_max]
      · simp [x]
      · intro j _ hj; simp [x, Pi.single_eq_of_ne hj]
      · intro h; exact False.elim (h (Finset.mem_univ i_max))
    have hval : vecNorm (diagonal (fun i => (c i : ℂ)) *ᵥ x) = C_max := by
      have hsq : vecNormSq (diagonal (fun i => (c i : ℂ)) *ᵥ x) = (c i_max) ^ 2 := by
        unfold vecNormSq
        rw [Finset.sum_eq_single i_max]
        · simp [x, mulVec_diagonal, Complex.normSq_ofReal, sq]
        · intro j _ hj; simp [x, mulVec_diagonal, Pi.single_eq_of_ne hj]
        · intro h; exact False.elim (h (Finset.mem_univ i_max))
      unfold vecNorm
      rw [hsq, Real.sqrt_sq (hc i_max)]
      exact hi_max.symm
    change C_max ≤ matOpNorm (diagonal (fun i => (c i : ℂ)))
    rw [← hval]
    exact le_csSup (bddAbove_matOpNorm_set _) ⟨x, hx_unit, rfl⟩

lemma matSqrtPD_diagonal_pos {d : ℕ} {f : Fin d → ℝ} (hf : ∀ i : Fin d, 0 < f i) :
    matSqrtPD (isPD_diagonal_real hf) = diagonal (fun i => (Real.sqrt (f i) : ℂ)) := by
  let S := matSqrtPD (isPD_diagonal_real hf)
  let D := diagonal (fun i => (Real.sqrt (f i) : ℂ))
  -- Prove `S = D` via positive-definite square uniqueness `(S + D)` invertible on commuting eigenbasis,
  -- or directly on each standard basis vector `e_i`: `(S^2 - D^2) = 0` and `(S + D)` is PD:
  have hS_pd : IsPD S := matSqrtPD_isPD (isPD_diagonal_real hf)
  have hD_pd : IsPD D := isPD_diagonal_real fun i => Real.sqrt_pos.mpr (hf i)
  have hSS : S * S = diagonal (fun i => (f i : ℂ)) := matSqrtPD_mul_self (isPD_diagonal_real hf)
  have hDD : D * D = diagonal (fun i => (f i : ℂ)) := by
    dsimp [D]
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      exact_mod_cast Real.mul_self_sqrt (le_of_lt (hf i))
    · simp [diagonal_apply_ne _ hij]
  -- `S` commutes with `S * S = diag(f)` and hence with `D = diag(√f)`? Even simpler:
  -- For each `i`, `S^2 e_i = f_i e_i`, so `(S - √f_i I)^2 e_i`? Wait: `(S^2 - f_i I) e_i = 0` means
  -- `(S + √f_i I)((S - √f_i I) e_i) = 0`, and `S + √f_i I` is STRICTLY POSITIVE DEFINITE, so
  -- `(S - √f_i I) e_i = 0`, i.e., `S e_i = √f_i e_i = D e_i`!!
  have hcol : ∀ i : Fin d, S *ᵥ Pi.single i 1 = D *ᵥ Pi.single i 1 := by
    intro i
    let α : ℝ := Real.sqrt (f i)
    let αc : ℂ := (α : ℂ)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (hf i)
    let w : Fin d → ℂ := (S - αc • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ Pi.single i 1
    have hprod_zero : (S + αc • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ w = 0 := by
      change (S + αc • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
        ((S - αc • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ Pi.single i 1) = 0
      rw [mulVec_mulVec]
      have halg : (S + αc • (1 : Matrix (Fin d) (Fin d) ℂ)) *
          (S - αc • (1 : Matrix (Fin d) (Fin d) ℂ)) =
          S * S - ((f i : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        have hα2 : αc * αc = ((f i : ℝ) : ℂ) := by
          dsimp [αc, α]
          exact_mod_cast Real.mul_self_sqrt (le_of_lt (hf i))
        rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, smul_smul, hα2]
        abel
      rw [halg, hSS, sub_mulVec, smul_mulVec, one_mulVec]
      ext j
      rw [Pi.sub_apply, mulVec_diagonal]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hPD_sum : IsPD (S + αc • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
      hS_pd.add_isPSD ((isPD_one d).smul_real hα_pos).isPSD
    have hw0 : w = 0 := by
      by_contra hne
      have hpos := hPD_sum.2 w hne
      unfold vecQuad at hpos
      rw [hprod_zero, dotProduct_zero, Complex.zero_re] at hpos
      linarith
    have h1 : S *ᵥ Pi.single i 1 = αc • Pi.single i 1 := by
      change (S - αc • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ Pi.single i 1 = 0 at hw0
      rw [sub_mulVec, smul_mulVec, one_mulVec] at hw0
      exact sub_eq_zero.mp hw0
    have h2 : D *ᵥ Pi.single i 1 = αc • Pi.single i 1 := by
      ext j
      dsimp [D, αc, α]
      rw [mulVec_diagonal]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    rw [h1, h2]
  ext r i
  have hri := congrFun (hcol i) r
  have hmul_single : ∀ M : Matrix (Fin d) (Fin d) ℂ, (M *ᵥ Pi.single i 1) r = M r i := by
    intro M
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hmul_single S, hmul_single D] at hri
  exact hri

/-- Exact formula for the genuine operator norm `operatorPencilRadius` on `PositiveDiagSpectralKernel`:
    `R_X(M, N) = max_{i : Fin d} √(m_i n_i)`. -/
theorem PositiveDiagSpectralKernel.operatorPencilRadius_eq (X : PositiveDiagSpectralKernel) :
    have : Nonempty (Fin X.d) := ⟨⟨0, X.hd⟩⟩
    operatorPencilRadius X.isPD_M X.isPD_N =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i => Real.sqrt (X.m i * X.n i)) := by
  intro _
  rw [operatorPencilRadius_eq_matOpNorm]
  have hM_sqrt : matSqrtPD X.isPD_M = diagonal (fun i => (Real.sqrt (X.m i) : ℂ)) :=
    matSqrtPD_diagonal_pos X.hm
  have hN_sqrt : matSqrtPD X.isPD_N = diagonal (fun i => (Real.sqrt (X.n i) : ℂ)) :=
    matSqrtPD_diagonal_pos X.hn
  rw [hM_sqrt, hN_sqrt, diagonal_mul_diagonal]
  have hdiag : (fun i : Fin X.d => (Real.sqrt (X.m i) : ℂ) * (Real.sqrt (X.n i) : ℂ)) =
      (fun i : Fin X.d => (Real.sqrt (X.m i * X.n i) : ℂ)) := by
    ext i
    rw [Real.sqrt_mul (le_of_lt (X.hm i))]
    push_cast
    rfl
  rw [hdiag]
  exact matOpNorm_diagonal_nonneg_real X.hd fun i => Real.sqrt_nonneg _

/-- Direct sum of two positive diagonal spectral kernels on `Fin (A.d + B.d)`. -/
def PositiveDiagSpectralKernel.directSum (A B : PositiveDiagSpectralKernel) : PositiveDiagSpectralKernel where
  d := A.d + B.d
  hd := Nat.add_pos_left A.hd B.d
  m := Fin.addCases A.m B.m
  n := Fin.addCases A.n B.n
  hm := fun k => Fin.addCases (motive := fun k => (0 : ℝ) < Fin.addCases A.m B.m k)
    (fun i => by rw [Fin.addCases_left]; exact A.hm i)
    (fun j => by rw [Fin.addCases_right]; exact B.hm j) k
  hn := fun k => Fin.addCases (motive := fun k => (0 : ℝ) < Fin.addCases A.n B.n k)
    (fun i => by rw [Fin.addCases_left]; exact A.hn i)
    (fun j => by rw [Fin.addCases_right]; exact B.hn j) k

/-- Kronecker tensor product of two positive diagonal spectral kernels on `Fin (A.d * B.d)`. -/
def PositiveDiagSpectralKernel.tensorProd (A B : PositiveDiagSpectralKernel) : PositiveDiagSpectralKernel where
  d := A.d * B.d
  hd := Nat.mul_pos A.hd B.hd
  m := fun p => A.m (finProdFinEquiv.symm p).1 * B.m (finProdFinEquiv.symm p).2
  n := fun p => A.n (finProdFinEquiv.symm p).1 * B.n (finProdFinEquiv.symm p).2
  hm := fun _ => mul_pos (A.hm _) (B.hm _)
  hn := fun _ => mul_pos (A.hn _) (B.hn _)

/-- Concrete operator-algebraic `SpectralTopSystem` instance built on genuine positive-definite
    diagonal spectral-kernel matrix pairs with `r(X) = operatorPencilRadius X.isPD_M X.isPD_N`. -/
def diagSpectralKernelSystem : SpectralTopSystem PositiveDiagSpectralKernel where
  unit :=
    { d := 1
      hd := Nat.one_pos
      m := fun _ => 1
      n := fun _ => 1
      hm := fun _ => one_pos
      hn := fun _ => one_pos }
  dsum := PositiveDiagSpectralKernel.directSum
  tensor := PositiveDiagSpectralKernel.tensorProd
  r := fun X => operatorPencilRadius X.isPD_M X.isPD_N
  r_pos := fun X => by
    have : Nonempty (Fin X.d) := ⟨⟨0, X.hd⟩⟩
    rw [X.operatorPencilRadius_eq]
    let i₀ : Fin X.d := ⟨0, X.hd⟩
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos (X.hm i₀) (X.hn i₀)))
      (Finset.le_sup' (fun i => Real.sqrt (X.m i * X.n i)) (Finset.mem_univ i₀))
  r_unit := by
    let U0 : PositiveDiagSpectralKernel :=
      { d := 1, hd := Nat.one_pos, m := fun _ => 1, n := fun _ => 1,
        hm := fun _ => one_pos, hn := fun _ => one_pos }
    change operatorPencilRadius U0.isPD_M U0.isPD_N = 1
    rw [U0.operatorPencilRadius_eq]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; simp [U0]
    · have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin 1)))
        (f := fun i => Real.sqrt (U0.m i * U0.n i)) (Finset.mem_univ 0)
      simp [U0] at h ⊢
  r_dsum := fun A B => by
    have : Nonempty (Fin A.d) := ⟨⟨0, A.hd⟩⟩
    have : Nonempty (Fin B.d) := ⟨⟨0, B.hd⟩⟩
    have : Nonempty (Fin (A.d + B.d)) := ⟨⟨0, Nat.add_pos_left A.hd B.d⟩⟩
    change operatorPencilRadius (A.directSum B).isPD_M (A.directSum B).isPD_N =
      max (operatorPencilRadius A.isPD_M A.isPD_N) (operatorPencilRadius B.isPD_M B.isPD_N)
    rw [(A.directSum B).operatorPencilRadius_eq, A.operatorPencilRadius_eq, B.operatorPencilRadius_eq]
    change Finset.sup' Finset.univ Finset.univ_nonempty
        (fun k : Fin (A.d + B.d) =>
          Real.sqrt (Fin.addCases A.m B.m k * Fin.addCases A.n B.n k)) = _
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k _
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.addCases_left, Fin.addCases_left]
        exact le_max_of_le_left
          (Finset.le_sup' (f := fun i' => Real.sqrt (A.m i' * A.n i')) (Finset.mem_univ i))
      · rw [Fin.addCases_right, Fin.addCases_right]
        exact le_max_of_le_right
          (Finset.le_sup' (f := fun j' => Real.sqrt (B.m j' * B.n j')) (Finset.mem_univ j))
    · rw [max_le_iff]
      constructor
      · rw [Finset.sup'_le_iff]
        intro i _
        have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (A.d + B.d))))
          (f := fun k => Real.sqrt (Fin.addCases A.m B.m k * Fin.addCases A.n B.n k))
          (Finset.mem_univ (Fin.castAdd B.d i))
        rw [Fin.addCases_left, Fin.addCases_left] at h
        exact h
      · rw [Finset.sup'_le_iff]
        intro j _
        have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (A.d + B.d))))
          (f := fun k => Real.sqrt (Fin.addCases A.m B.m k * Fin.addCases A.n B.n k))
          (Finset.mem_univ (Fin.natAdd A.d j))
        rw [Fin.addCases_right, Fin.addCases_right] at h
        exact h
  r_tensor := fun A B => by
    let AB := A.tensorProd B
    have : Nonempty (Fin A.d) := ⟨⟨0, A.hd⟩⟩
    have : Nonempty (Fin B.d) := ⟨⟨0, B.hd⟩⟩
    have : Nonempty (Fin AB.d) := ⟨⟨0, AB.hd⟩⟩
    change operatorPencilRadius AB.isPD_M AB.isPD_N =
      operatorPencilRadius A.isPD_M A.isPD_N * operatorPencilRadius B.isPD_M B.isPD_N
    rw [AB.operatorPencilRadius_eq, A.operatorPencilRadius_eq, B.operatorPencilRadius_eq]
    have hpt : ∀ p : Fin (A.d * B.d),
        Real.sqrt (AB.m p * AB.n p) =
          Real.sqrt (A.m (finProdFinEquiv.symm p).1 * A.n (finProdFinEquiv.symm p).1) *
          Real.sqrt (B.m (finProdFinEquiv.symm p).2 * B.n (finProdFinEquiv.symm p).2) := by
      intro p
      dsimp [AB, PositiveDiagSpectralKernel.tensorProd]
      have hreorder :
          (A.m (finProdFinEquiv.symm p).1 * B.m (finProdFinEquiv.symm p).2) *
          (A.n (finProdFinEquiv.symm p).1 * B.n (finProdFinEquiv.symm p).2) =
          (A.m (finProdFinEquiv.symm p).1 * A.n (finProdFinEquiv.symm p).1) *
          (B.m (finProdFinEquiv.symm p).2 * B.n (finProdFinEquiv.symm p).2) := by ring
      rw [hreorder, Real.sqrt_mul (le_of_lt (mul_pos (A.hm _) (A.hn _)))]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro p _
      rw [hpt p]
      exact mul_le_mul
        (Finset.le_sup' (f := fun i => Real.sqrt (A.m i * A.n i)) (Finset.mem_univ _))
        (Finset.le_sup' (f := fun j => Real.sqrt (B.m j * B.n j)) (Finset.mem_univ _))
        (Real.sqrt_nonneg _)
        (le_trans (Real.sqrt_nonneg _)
          (Finset.le_sup' (f := fun i => Real.sqrt (A.m i * A.n i)) (Finset.mem_univ ⟨0, A.hd⟩)))
    · obtain ⟨i_max, _, hi_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Real.sqrt (A.m i * A.n i))
      obtain ⟨j_max, _, hj_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => Real.sqrt (B.m j * B.n j))
      let p_max := finProdFinEquiv (i_max, j_max)
      have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin AB.d)))
        (f := fun p => Real.sqrt (AB.m p * AB.n p)) (Finset.mem_univ p_max)
      rw [hpt p_max] at hle
      simp only [p_max, Equiv.symm_apply_apply] at hle
      rw [hi_max, hj_max]
      exact hle

end ExpErrorSpectralKernel
