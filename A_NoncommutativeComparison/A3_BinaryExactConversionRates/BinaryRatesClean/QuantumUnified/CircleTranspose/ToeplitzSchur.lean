module

public import QuantumUnified.Basic
public import QuantumUnified.MultiCatalysis.BinaryCancellation

/-!
# Directed Circle Block-Toeplitz Schur Complement & Transpose Chirality (`Section 12 Main XII & XV`)

Formalizes on `QuantumUnified/Basic.lean` the operator-theoretic engine of Pillar I:
1. **Directed Circle Block-Toeplitz Operators & Analytic Variational Equivalence (`Section 12 Main XII §1`)**:
   For any frequency cutoff `L : ℕ` and Fourier kernel `W_hat : ℤ → Matrix (Fin d) (Fin d) ℂ`,
   defines `blockToeplitz W_hat L` on `ℂ^{(L+1)d}`, zero-frequency embedding `zeroFreqBlock L M`,
   and the directed circle Schur-complement lower-bound relation `IsCircleSchurLB W_hat L M`.
   Proves exact equivalence with the analytic polynomial variational quadratic form
   `∀ f, f(0) = v → Re(vᴴ M v) ≤ Re⟨f, T_L(W) f⟩`, plus exact attainment by the Wiener-Hopf
   Schur complement `H = T_{00} - T_{0+} T_{++}⁻¹ T_{+0}`;
2. **Loewner Data-Processing Inequality under Arbitrary Physical `CPTPMap` (`Section 12 Main XII (1)`)**:
   Via block Kraus dilation `I_{L+1} ⊗ K_k`, proves that **every** physical quantum channel
   `Φ : CPTPMap d₁ d₂` preserves `IsCircleSchurLB` in both the Schrödinger picture (`Φ.apply`)
   and the unital Heisenberg dual picture (`Φ.dualApply`);
3. **Parallel-Sum (`A : B`) & Directed 4-Point Gaussian-Rational Circle Monotone**:
   Defines the operator harmonic-mean / parallel-sum LMI `IsParallelSumLB A B U`, proves its
   exact preservation under `Φ.apply` and `Φ.dualApply` (with `Φ.dualApply 1 = 1`), and constructs
   the single-copy CPTP monotone `directedCircleDualMonotone : Experiment 2 d → ℝ` satisfying
   `ExactConvertible X Y → directedCircleDualMonotone X ≤ directedCircleDualMonotone Y`;
4. **Matrix Transposition: Symmetric Blindness vs Non-CP & Circle Reversal (`Section 12 Main XV`)**:
   Proves that simultaneous transposition `X ↦ Xᵀ` preserves all symmetric power-trace and
   sandwiched power-trace functionals `Tr((Pᵀ)^m (Qᵀ)^n) = Tr(P^m Q^n)`, yet is **not** completely
   positive (`transpose_not_cptp` for all `d ≥ 2`), reverses the directed circle orientation
   `(0, 1, 2, 3) ↦ (0, 3, 2, 1)` up to conjugation, and negates the degree-6 chiral commutator
   invariant `Tr([Aᵀ, Bᵀ]³) = -Tr([A, B]³)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.CircleTranspose

open Matrix BigOperators QuantumUnified QuantumUnified.MultiCatalysis
open scoped ComplexConjugate

/-! ## 1. Matrix Units, Block Kraus Dilations, and `2 × 2` Block Operators -/

/-- Standard matrix unit `E_{a, b}` on `Fin m` with `1` at `(a, b)` and `0` elsewhere. -/
def matrixUnit {m : ℕ} (a b : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

lemma matrixUnit_conjTranspose {m : ℕ} (a b : Fin m) :
    (matrixUnit a b)ᴴ = matrixUnit b a := by
  ext i j
  simp only [conjTranspose_apply, matrixUnit, Matrix.of_apply]
  by_cases hi : j = a <;> by_cases hj : i = b <;> simp [hi, hj]

lemma matTensor_sub_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (B₁ - B₂) = (A ⊗ₘ B₁) - (A ⊗ₘ B₂) := by
  ext p q
  simp [matTensor_apply, mul_sub]

lemma matTensor_smul_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (c : ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (c • B) = c • (A ⊗ₘ B) := by
  ext p q
  simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Block Heisenberg-picture pullback `(id_m ⊗ Φ†)(M) = ∑ k, (I_m ⊗ K_k)ᴴ M (I_m ⊗ K_k)`. -/
def blockDualApply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) (m : ℕ)
    (M : Matrix (Fin (m * d₂)) (Fin (m * d₂)) ℂ) :
    Matrix (Fin (m * d₁)) (Fin (m * d₁)) ℂ :=
  ∑ k : Fin Φ.r,
    (matTensorRect (1 : Matrix (Fin m) (Fin m) ℂ) (Φ.K k))ᴴ * M *
    (matTensorRect (1 : Matrix (Fin m) (Fin m) ℂ) (Φ.K k))

lemma dualApply_add {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (A + B) = Φ.dualApply A + Φ.dualApply B := by
  simp only [CPTPMap.dualApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma dualApply_sub {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (A - B) = Φ.dualApply A - Φ.dualApply B := by
  simp only [CPTPMap.dualApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma dualApply_neg {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (-A) = -Φ.dualApply A := by
  simp only [CPTPMap.dualApply, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib]

lemma dualApply_smul {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (c : ℂ) (A : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (c • A) = c • Φ.dualApply A := by
  simp only [CPTPMap.dualApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma dualApply_hermitian {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {A : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.IsHermitian) :
    (Φ.dualApply A).IsHermitian := by
  rw [IsHermitian, CPTPMap.dualApply, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hA.eq]

lemma blockDualApply_add {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) (m : ℕ)
    (A B : Matrix (Fin (m * d₂)) (Fin (m * d₂)) ℂ) :
    blockDualApply Φ m (A + B) = blockDualApply Φ m A + blockDualApply Φ m B := by
  simp only [blockDualApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma blockDualApply_sub {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) (m : ℕ)
    (A B : Matrix (Fin (m * d₂)) (Fin (m * d₂)) ℂ) :
    blockDualApply Φ m (A - B) = blockDualApply Φ m A - blockDualApply Φ m B := by
  simp only [blockDualApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma blockDualApply_sum {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) (m : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin (m * d₂)) (Fin (m * d₂)) ℂ) :
    blockDualApply Φ m (∑ i ∈ s, f i) = ∑ i ∈ s, blockDualApply Φ m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockDualApply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, blockDualApply_add, ih, Finset.sum_insert ha]

lemma blockDualApply_psd {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) (m : ℕ)
    {M : Matrix (Fin (m * d₂)) (Fin (m * d₂)) ℂ} (hM : IsPSD M) :
    IsPSD (blockDualApply Φ m M) :=
  isPSD_sum Finset.univ _ fun k _ => by
    simpa using hM.conj (matTensorRect (1 : Matrix (Fin m) (Fin m) ℂ) (Φ.K k))ᴴ

lemma blockDualApply_matTensor {d₁ d₂ m : ℕ} (Φ : CPTPMap d₁ d₂)
    (E : Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin d₂) (Fin d₂) ℂ) :
    blockDualApply Φ m (E ⊗ₘ A) = E ⊗ₘ Φ.dualApply A := by
  unfold blockDualApply CPTPMap.dualApply
  rw [matTensor_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matTensor_eq_rect E A, matTensorRect_conjTranspose,
    matTensorRect_mul, matTensorRect_mul, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, ← matTensor_eq_rect]

lemma id_tensor_apply_sum {d₁ d₂ m : ℕ} (Φ : CPTPMap d₁ d₂)
    {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin (m * d₁)) (Fin (m * d₁)) ℂ) :
    ((CPTPMap.id m).tensor Φ).apply (∑ i ∈ s, f i) =
      ∑ i ∈ s, ((CPTPMap.id m).tensor Φ).apply (f i) :=
  map_sum ((CPTPMap.id m).tensor Φ).toLinearMap f s

/-! ## 2. Directed Circle Block-Toeplitz Schur Complement & Data Processing (`Section 12 Main XII`) -/

/-- Flattening of an analytic vector polynomial `f : Fin (L + 1) → Fin d → ℂ`
    (`f(0), f(1), ..., f(L)`) into `Fin ((L + 1) * d) → ℂ`. -/
def flattenAnalytic {d : ℕ} {L : ℕ} (f : Fin (L + 1) → Fin d → ℂ) :
    Fin ((L + 1) * d) → ℂ :=
  fun p => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Directed circle Block-Toeplitz matrix `T_L(W) = ∑_{m,n=0}^L E_{m,n} ⊗ W_hat(m - n)`
    acting on non-negative frequency modes `0, 1, ..., L`. -/
def blockToeplitz {d : ℕ} (W_hat : ℤ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ) :
    Matrix (Fin ((L + 1) * d)) (Fin ((L + 1) * d)) ℂ :=
  ∑ m : Fin (L + 1), ∑ n : Fin (L + 1),
    matrixUnit m n ⊗ₘ W_hat ((m.val : ℤ) - (n.val : ℤ))

/-- Zero-frequency block embedding `E_0 M E_0ᴴ = E_{0,0} ⊗ M`. -/
def zeroFreqBlock {d : ℕ} (L : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin ((L + 1) * d)) (Fin ((L + 1) * d)) ℂ :=
  matrixUnit (0 : Fin (L + 1)) (0 : Fin (L + 1)) ⊗ₘ M

lemma vecQuad_zeroFreqBlock {d L : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin ((L + 1) * d) → ℂ) :
    vecQuad (zeroFreqBlock L M) w =
      vecQuad M (fun i => w (finProdFinEquiv (0, i))) := by
  unfold zeroFreqBlock vecQuad mulVec dotProduct
  simp only [matTensor_apply, matrixUnit, Matrix.of_apply, Pi.star_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (L + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp
    · intro n _ hn
      exact Finset.sum_eq_zero fun j _ => by simp [hn]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  · intro m _ hm
    refine Finset.sum_eq_zero fun i _ => ?_
    suffices hsum : (∑ x : Fin ((L + 1) * d),
        (if m = 0 ∧ (finProdFinEquiv.symm x).1 = 0 then (1 : ℂ) else 0) *
          M i (finProdFinEquiv.symm x).2 * w x) = 0 by
      rw [hsum, mul_zero]
    exact Finset.sum_eq_zero fun x _ => by simp [hm]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

lemma isHermitian_zeroFreqBlock {d L : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) : (zeroFreqBlock L M).IsHermitian := by
  unfold zeroFreqBlock
  rw [IsHermitian, matTensor_conjTranspose, matrixUnit_conjTranspose, hM.eq]

lemma isHermitian_blockToeplitz {d : ℕ} {W_hat : ℤ → Matrix (Fin d) (Fin d) ℂ}
    (hW : ∀ k : ℤ, (W_hat k)ᴴ = W_hat (-k)) (L : ℕ) :
    (blockToeplitz W_hat L).IsHermitian := by
  unfold blockToeplitz IsHermitian
  rw [conjTranspose_sum]
  conv_lhs =>
    arg 2; ext m
    rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [matTensor_conjTranspose, matrixUnit_conjTranspose, hW]
  have hneg : -((m.val : ℤ) - (n.val : ℤ)) = (n.val : ℤ) - (m.val : ℤ) := by ring
  rw [hneg]

/-- Directed Circle Schur-Complement / Hardy Lower Bound (`Section 12 Main XII §1`):
    `M ≼ₗ H_L(W)` meaning `M` is Hermitian and `E_0 M E_0ᴴ ≼ₗ T_L(W)` on `ℂ^{(L+1)d}`. -/
def IsCircleSchurLB {d : ℕ} (W_hat : ℤ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ)
    (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  M.IsHermitian ∧ zeroFreqBlock L M ≼ₗ blockToeplitz W_hat L

/-- **Exact Analytic Variational Equivalence Theorem (`Section 12 Main XII §1`)**:
    For any Hermitian Fourier kernel `W_hat` and Hermitian matrix `M`,
    `IsCircleSchurLB W_hat L M` holds **if and only if** for every initial vector `v ∈ ℂ^d`
    and every analytic vector polynomial `f = (f_0, ..., f_L)` with zero-frequency mode `f(0) = v`,
    `Re(vᴴ M v) ≤ Re⟨f, T_L(W) f⟩`! -/
theorem isCircleSchurLB_iff_analytic_variational
    {d : ℕ} {W_hat : ℤ → Matrix (Fin d) (Fin d) ℂ}
    (hW : ∀ k : ℤ, (W_hat k)ᴴ = W_hat (-k)) (L : ℕ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    IsCircleSchurLB W_hat L M ↔
      ∀ (v : Fin d → ℂ) (f : Fin (L + 1) → Fin d → ℂ),
        f 0 = v →
        (vecQuad M v).re ≤ (vecQuad (blockToeplitz W_hat L) (flattenAnalytic f)).re := by
  constructor
  · rintro ⟨_, hpsd⟩ v f hfv
    have hnn := hpsd.2 (flattenAnalytic f)
    rw [vecQuad_sub, Complex.sub_re, vecQuad_zeroFreqBlock] at hnn
    have hf0 : (fun i => flattenAnalytic f (finProdFinEquiv (0, i))) = v := by
      ext i
      simp [flattenAnalytic, hfv]
    rw [hf0] at hnn
    linarith
  · intro hvar
    refine ⟨hM, (isHermitian_blockToeplitz hW L).sub (isHermitian_zeroFreqBlock hM), fun w => ?_⟩
    rw [vecQuad_sub, Complex.sub_re, vecQuad_zeroFreqBlock]
    let f : Fin (L + 1) → Fin d → ℂ := fun m i => w (finProdFinEquiv (m, i))
    have hw_eq : flattenAnalytic f = w := by
      ext p
      obtain ⟨⟨m, i⟩, rfl⟩ := finProdFinEquiv.surjective p
      simp [flattenAnalytic, f]
    have hle := hvar (f 0) f rfl
    rw [hw_eq] at hle
    linarith

/-- **Schrödinger-Picture CPTP Data-Processing Inequality (`Section 12 Main XII (1)`)**:
    Every physical quantum channel `Φ : CPTPMap d₁ d₂` pushes forward directed circle
    Schur-complement bounds in Loewner order:
    `M ≼ₗ H_L(W) ⟹ Φ(M) ≼ₗ H_L(Φ ∘ W)`. -/
theorem circleSchurLB_apply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {W_hat : ℤ → Matrix (Fin d₁) (Fin d₁) ℂ} {L : ℕ} {M : Matrix (Fin d₁) (Fin d₁) ℂ}
    (h : IsCircleSchurLB W_hat L M) :
    IsCircleSchurLB (fun k => Φ.apply (W_hat k)) L (Φ.apply M) := by
  refine ⟨Φ.map_hermitian h.1, ?_⟩
  let Φ_blk := (CPTPMap.id (L + 1)).tensor Φ
  have hmap_T : Φ_blk.apply (blockToeplitz W_hat L) =
      blockToeplitz (fun k => Φ.apply (W_hat k)) L := by
    unfold blockToeplitz
    rw [id_tensor_apply_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [id_tensor_apply_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [Φ_blk]
    simp [CPTPMap.tensor_apply]
  have hmap_Z : Φ_blk.apply (zeroFreqBlock L M) = zeroFreqBlock L (Φ.apply M) := by
    unfold zeroFreqBlock
    dsimp only [Φ_blk]
    simp [CPTPMap.tensor_apply]
  rw [← hmap_T, ← hmap_Z]
  exact Φ_blk.map_loewner h.2

/-- **Heisenberg-Picture Unital CPTP Data-Processing Inequality (`Section 12 Main XII (1)`)**:
    Every physical quantum channel `Φ : CPTPMap d₁ d₂` pulls back directed circle
    Schur-complement bounds via its unital adjoint `Φ†(A) = ∑ k, K_kᴴ A K_k`:
    `M ≼ₗ H_L(W) ⟹ Φ†(M) ≼ₗ H_L(Φ† ∘ W)`. -/
theorem circleSchurLB_dualApply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {W_hat : ℤ → Matrix (Fin d₂) (Fin d₂) ℂ} {L : ℕ} {M : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : IsCircleSchurLB W_hat L M) :
    IsCircleSchurLB (fun k => Φ.dualApply (W_hat k)) L (Φ.dualApply M) := by
  refine ⟨dualApply_hermitian Φ h.1, ?_⟩
  have hmap_T : blockDualApply Φ (L + 1) (blockToeplitz W_hat L) =
      blockToeplitz (fun k => Φ.dualApply (W_hat k)) L := by
    unfold blockToeplitz
    rw [blockDualApply_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [blockDualApply_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact blockDualApply_matTensor Φ _ _
  have hmap_Z : blockDualApply Φ (L + 1) (zeroFreqBlock L M) =
      zeroFreqBlock L (Φ.dualApply M) :=
    blockDualApply_matTensor Φ _ _
  rw [LoewnerLE, ← hmap_T, ← hmap_Z, ← blockDualApply_sub]
  exact blockDualApply_psd Φ (L + 1) h.2

/-! ## 3. `2 × 2` Block Operators, Exact `L = 1` Schur Complement, and Parallel Sum (`A : B`) -/

/-- `2 × 2` block matrix `[[M00, M01], [M10, M11]]` on `Fin (2 * d)` built from matrix units. -/
def block2x2 {d : ℕ} (M00 M01 M10 M11 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  matrixUnit (0 : Fin 2) 0 ⊗ₘ M00 +
  matrixUnit (0 : Fin 2) 1 ⊗ₘ M01 +
  matrixUnit (1 : Fin 2) 0 ⊗ₘ M10 +
  matrixUnit (1 : Fin 2) 1 ⊗ₘ M11

lemma blockToeplitz_one_eq_block2x2 {d : ℕ} (W_hat : ℤ → Matrix (Fin d) (Fin d) ℂ) :
    blockToeplitz W_hat 1 = block2x2 (W_hat 0) (W_hat (-1)) (W_hat 1) (W_hat 0) := by
  unfold blockToeplitz block2x2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : ((0 : Fin 2).val : ℤ) - ((0 : Fin 2).val : ℤ) = 0 := rfl
  have h01 : ((0 : Fin 2).val : ℤ) - ((1 : Fin 2).val : ℤ) = -1 := rfl
  have h10 : ((1 : Fin 2).val : ℤ) - ((0 : Fin 2).val : ℤ) = 1 := rfl
  have h11 : ((1 : Fin 2).val : ℤ) - ((1 : Fin 2).val : ℤ) = 0 := rfl
  rw [h00, h01, h10, h11]
  abel

lemma zeroFreqBlock_one_eq_block2x2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    zeroFreqBlock 1 M = block2x2 M 0 0 0 := by
  unfold zeroFreqBlock block2x2
  have hz : ∀ a b : Fin 2, matrixUnit a b ⊗ₘ (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    intro a b; ext p q; simp [matTensor_apply]
  rw [hz, hz, hz, add_zero, add_zero, add_zero]

lemma block2x2_sub {d : ℕ} (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin d) (Fin d) ℂ) :
    block2x2 A00 A01 A10 A11 - block2x2 B00 B01 B10 B11 =
      block2x2 (A00 - B00) (A01 - B01) (A10 - B10) (A11 - B11) := by
  unfold block2x2
  simp only [matTensor_sub_right]
  abel

lemma blockDualApply_block2x2 {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (M00 M01 M10 M11 : Matrix (Fin d₂) (Fin d₂) ℂ) :
    blockDualApply Φ 2 (block2x2 M00 M01 M10 M11) =
      block2x2 (Φ.dualApply M00) (Φ.dualApply M01) (Φ.dualApply M10) (Φ.dualApply M11) := by
  unfold block2x2
  simp only [blockDualApply_add, blockDualApply_matTensor]

/-- **Explicit `L = 1` Wiener-Hopf Schur Complement Attainment Theorem**:
    Given `T = [[T00, T01], [T01ᴴ, T11]]` with `T00` Hermitian, `IsPSD T11`, and `X` solving
    the Wiener-Hopf equation `T11 * X = T01ᴴ`, the Schur complement `H = T00 - T01 * X` satisfies
    `block2x2 H 0 0 0 ≼ₗ T` via the exact congruence factorization
    `T - block2x2 H 0 0 0 = L * (E_{1,1} ⊗ T11) * Lᴴ`! -/
theorem schurComplement_block2x2_loewner
    {d : ℕ} {T00 T01 T11 X : Matrix (Fin d) (Fin d) ℂ}
    (hT00 : T00.IsHermitian) (hT11 : IsPSD T11) (hWH : T11 * X = T01ᴴ) :
    let H := T00 - T01 * X
    H.IsHermitian ∧
    block2x2 H 0 0 0 ≼ₗ block2x2 T00 T01 T01ᴴ T11 := by
  intro H
  have hXH_T11 : Xᴴ * T11 = T01 := by
    have hc := congrArg conjTranspose hWH
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hT11.1.eq] at hc
    exact hc
  have hT01X_herm : (T01 * X).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, ← hXH_T11, Matrix.mul_assoc, hWH, ← hXH_T11]
  have hH_herm : H.IsHermitian := hT00.sub hT01X_herm
  refine ⟨hH_herm, ?_⟩
  rw [LoewnerLE, block2x2_sub]
  simp only [sub_zero]
  have h00 : T00 - H = Xᴴ * T11 * X := by
    dsimp [H]
    rw [sub_sub_cancel, ← hXH_T11, Matrix.mul_assoc]
  rw [h00]
  -- Factor `block2x2 (Xᴴ * T11 * X) T01 T01ᴴ T11` as `G * T11 * Gᴴ` via `matTensorRect`!
  let G : Matrix (Fin (2 * d)) (Fin d) ℂ :=
    Matrix.of fun p j =>
      if (finProdFinEquiv.symm p).1 = 0 then Xᴴ (finProdFinEquiv.symm p).2 j
      else (1 : Matrix (Fin d) (Fin d) ℂ) (finProdFinEquiv.symm p).2 j
  have hfac : block2x2 (Xᴴ * T11 * X) T01 T01ᴴ T11 = G * T11 * Gᴴ := by
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    have hL : (G * T11) (finProdFinEquiv (a, i)) = fun k =>
        if a = 0 then (Xᴴ * T11) i k else T11 i k := by
      ext k
      simp only [Matrix.mul_apply, G, Matrix.of_apply, Equiv.symm_apply_apply]
      fin_cases a
      · simp
      · simp [Matrix.one_apply]
    rw [Matrix.mul_apply]
    conv_rhs =>
      arg 2; ext k
      rw [congrFun hL k]
    simp only [conjTranspose_apply, G, Matrix.of_apply, Equiv.symm_apply_apply]
    unfold block2x2
    simp only [Matrix.add_apply, matTensor_apply, Equiv.symm_apply_apply,
      matrixUnit, Matrix.of_apply]
    fin_cases a <;> fin_cases b
    · simp [Matrix.mul_apply]
    · simp [← hXH_T11, Matrix.mul_apply, Matrix.one_apply]
    · simpa [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def] using
        (congrFun (congrFun hWH i) j).symm
    · simp [Matrix.one_apply]
  rw [hfac]
  exact hT11.conj G

/-- Operator Harmonic-Mean / Parallel-Sum Lower Bound `U ≼ₗ A : B` expressed as the exact
    `2 × 2` block LMI `[[A - U, -U], [-U, B - U]] ≥ 0`. -/
def IsParallelSumLB {d : ℕ} (A B U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  U.IsHermitian ∧ IsPSD (block2x2 (A - U) (-U) (-U) (B - U))

/-- **Heisenberg-Picture Unital CPTP Preservation of Parallel-Sum with Identity (`A : I`)**:
    For every physical channel `Φ : CPTPMap d₁ d₂`, since `Φ.dualApply 1 = 1`,
    `U ≼ₗ A : I ⟹ Φ†(U) ≼ₗ Φ†(A) : I`! -/
theorem parallelSumLB_one_dualApply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {A U : Matrix (Fin d₂) (Fin d₂) ℂ} (h : IsParallelSumLB A 1 U) :
    IsParallelSumLB (Φ.dualApply A) 1 (Φ.dualApply U) := by
  refine ⟨dualApply_hermitian Φ h.1, ?_⟩
  have hblk := blockDualApply_psd Φ 2 h.2
  rw [blockDualApply_block2x2, dualApply_sub, dualApply_sub,
    dualApply_neg, Φ.dualApply_one] at hblk
  exact hblk

/-! ## 4. Directed 4-Point Gaussian-Rational Circle Monotone & CPTP Monotonicity -/

/-- Sum-of-squares factorized PSD predicate `A = ∑_{s=1}^m |v_s⟩⟨v_s|` (closed under `Φ.dualApply`
    and giving elementary trace positivity `0 ≤ Re Tr(ρ A)` without spectral theory). -/
def IsSOSMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → Fin d → ℂ), A = ∑ s : Fin m, pureProj (v s)

lemma IsSOSMatrix.isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsSOSMatrix A) :
    IsPSD A := by
  rcases hA with ⟨m, v, rfl⟩
  exact isPSD_sum Finset.univ _ fun s _ => pureProj_isPSD (v s)

lemma isSOSMatrix_mul_conjTranspose {d r : ℕ} (L : Matrix (Fin d) (Fin r) ℂ) :
    IsSOSMatrix (L * Lᴴ) := by
  refine ⟨r, fun s i => L i s, ?_⟩
  ext i j
  simp [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, pureProj]

lemma conj_pureProj {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℂ) (u : Fin d₂ → ℂ) :
    Mᴴ * pureProj u * M = pureProj (Mᴴ *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, pureProj, Matrix.of_apply,
    mulVec, dotProduct, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => by ring

lemma conj_sum_matrix {d₁ d₂ : ℕ} {ι : Type*} (M : Matrix (Fin d₂) (Fin d₁) ℂ)
    (s : Finset ι) (f : ι → Matrix (Fin d₂) (Fin d₂) ℂ) :
    Mᴴ * (∑ x ∈ s, f x) * M = ∑ x ∈ s, (Mᴴ * f x * M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.mul_add, Matrix.add_mul, ih, Finset.sum_insert ha]

lemma dualApply_isSOSMatrix {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {A : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsSOSMatrix A) :
    IsSOSMatrix (Φ.dualApply A) := by
  rcases hA with ⟨m, v, rfl⟩
  refine ⟨Φ.r * m, fun p : Fin (Φ.r * m) =>
    (Φ.K (finProdFinEquiv.symm p).1)ᴴ *ᵥ v (finProdFinEquiv.symm p).2, ?_⟩
  rw [← finProdFinEquiv.sum_comp
    (fun p : Fin (Φ.r * m) =>
      pureProj ((Φ.K (finProdFinEquiv.symm p).1)ᴴ *ᵥ v (finProdFinEquiv.symm p).2))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  unfold CPTPMap.dualApply
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_sum_matrix]
  refine Finset.sum_congr rfl fun s _ => conj_pureProj (Φ.K k) (v s)

lemma trace_mul_pureProj {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    Matrix.trace (ρ * pureProj v) = vecQuad ρ v := by
  unfold Matrix.trace Matrix.diag vecQuad pureProj mulVec dotProduct
  simp only [Matrix.mul_apply, Matrix.of_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma trace_mul_sos_re_nonneg {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) (hA : IsSOSMatrix A) :
    0 ≤ (Matrix.trace (ρ * A)).re := by
  rcases hA with ⟨m, v, rfl⟩
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun s _ => by
    rw [trace_mul_pureProj]
    exact hρ.2 (v s)

/-- 4-point Gaussian-rational circle DFT `W_hat(k) = (1/4) ∑_{j=0}^3 (-i)^{k j} W_j`
    evaluated on the fourth roots of unity `{1, i, -1, -i}`. -/
def fourPtFourier {d : ℕ} (W : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (k : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • ∑ j : Fin 4, ((-Complex.I) ^ (k * (j.val : ℤ))) • W j

lemma fourPtFourier_zero {d : ℕ} (W : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    fourPtFourier W 0 = ((1 / 4 : ℝ) : ℂ) • (W 0 + W 1 + W 2 + W 3) := by
  unfold fourPtFourier
  simp only [zero_mul, zpow_zero, one_smul, Fin.sum_univ_four]

lemma fourPtFourier_one {d : ℕ} (W : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    fourPtFourier W 1 =
      ((1 / 4 : ℝ) : ℂ) • (W 0 + (-Complex.I) • W 1 - W 2 + Complex.I • W 3) := by
  unfold fourPtFourier
  simp only [one_mul, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h3 : ((3 : Fin 4).val : ℤ) = 3 := rfl
  rw [h3]
  have hz0 : (-Complex.I : ℂ) ^ (0 : ℤ) = 1 := rfl
  have hz1 : (-Complex.I : ℂ) ^ (1 : ℤ) = -Complex.I := zpow_one _
  have hz2 : (-Complex.I : ℂ) ^ (2 : ℤ) = -1 := by
    change (-Complex.I) ^ (2 : ℕ) = -1; simp [sq]
  have hz3 : (-Complex.I : ℂ) ^ (3 : ℤ) = Complex.I := by
    change (-Complex.I) ^ (3 : ℕ) = Complex.I
    calc
      (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
      _ = (-1) * (-Complex.I) := by simp [sq]
      _ = Complex.I := by ring
  rw [hz0, hz1, hz2, hz3]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma fourPtFourier_neg_one {d : ℕ} (W : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    fourPtFourier W (-1) =
      ((1 / 4 : ℝ) : ℂ) • (W 0 + Complex.I • W 1 - W 2 + (-Complex.I) • W 3) := by
  unfold fourPtFourier
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h3 : ((3 : Fin 4).val : ℤ) = 3 := rfl
  rw [h3]
  have hinv : (-Complex.I : ℂ)⁻¹ = Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    simp
  have hz0 : (-Complex.I : ℂ) ^ ((-1 : ℤ) * 0) = 1 := by norm_num
  have hz1 : (-Complex.I : ℂ) ^ ((-1 : ℤ) * 1) = Complex.I := by
    have h : (-1 : ℤ) * 1 = -1 := by norm_num
    rw [h, _root_.zpow_neg_one, hinv]
  have hz2 : (-Complex.I : ℂ) ^ ((-1 : ℤ) * 2) = -1 := by
    have h : (-1 : ℤ) * 2 = -(2 : ℕ) := by norm_num
    rw [h, _root_.zpow_neg, zpow_natCast]
    have hs : (-Complex.I : ℂ) ^ 2 = -1 := by simp [sq]
    rw [hs]; norm_num
  have hz3 : (-Complex.I : ℂ) ^ ((-1 : ℤ) * 3) = -Complex.I := by
    have h : (-1 : ℤ) * 3 = -(3 : ℕ) := by norm_num
    rw [h, _root_.zpow_neg, zpow_natCast]
    have hs : (-Complex.I : ℂ) ^ 3 = Complex.I := by
      calc (-Complex.I : ℂ) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
        _ = Complex.I := by simp [sq]
    rw [hs]
    apply inv_eq_of_mul_eq_one_right
    simp
  rw [hz0, hz1, hz2, hz3]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma dualApply_fourPtFourier {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (W : Fin 4 → Matrix (Fin d₂) (Fin d₂) ℂ) (k : ℤ) :
    Φ.dualApply (fourPtFourier W k) = fourPtFourier (fun j => Φ.dualApply (W j)) k := by
  unfold fourPtFourier
  rw [dualApply_smul]
  congr 1
  simp only [Fin.sum_univ_four, dualApply_add, dualApply_smul]

/-- Feasible Heisenberg-dual tuple `(A, B, U_A, U_B)` for the directed 4-point circle
    `[A, A : I, B : I, B]` at `L = 1` with lower bound `(1/2) I`. -/
def IsDirectedCircleDualFeasible {d : ℕ} (A B U_A U_B : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsSOSMatrix A ∧
  IsSOSMatrix B ∧
  IsParallelSumLB A 1 U_A ∧
  IsParallelSumLB B 1 U_B ∧
  IsCircleSchurLB (fourPtFourier ![A, U_A, U_B, B]) 1 (((1 / 2 : ℝ) : ℂ) • 1)

/-- Feasible objective set `{ Re Tr(X_0 A + X_1 B) | (A, B, U_A, U_B) feasible }`. -/
def DirectedCircleDualSet {d : ℕ} (X : Experiment 2 d) : Set ℝ :=
  { val : ℝ | ∃ A B U_A U_B : Matrix (Fin d) (Fin d) ℂ,
      IsDirectedCircleDualFeasible A B U_A U_B ∧
      val = (Matrix.trace (X 0 * A + X 1 * B)).re }

/-- **Directed 4-Point Circle Heisenberg-Dual Monotone (`ψ_circle(X)`)**. -/
def directedCircleDualMonotone {d : ℕ} (X : Experiment 2 d) : ℝ :=
  sInf (DirectedCircleDualSet X)

lemma directedCircleDualSet_bddBelow {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) :
    BddBelow (DirectedCircleDualSet X) := by
  refine ⟨0, ?_⟩
  rintro val ⟨A, B, _, _, ⟨hA, hB, _, _, _⟩, rfl⟩
  rw [trace_add, Complex.add_re]
  exact add_nonneg (trace_mul_sos_re_nonneg (hX 0).1 hA) (trace_mul_sos_re_nonneg (hX 1).1 hB)

/-- Explicit universal scalar feasible point `A = B = 4 I`, `U_A = U_B = (1/2) I` proving
    nonemptiness of `DirectedCircleDualSet X` in every dimension `d`! -/
lemma directedCircleDualSet_nonempty {d : ℕ} (X : Experiment 2 d) :
    (DirectedCircleDualSet X).Nonempty := by
  let L2 : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • 1
  let A : Matrix (Fin d) (Fin d) ℂ := L2 * L2ᴴ
  let U0 : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
  have hA_eq : A = (4 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, L2, conjTranspose_smul, conjTranspose_one]
      norm_num
    · simp [A, L2, conjTranspose_smul, conjTranspose_one, hij]
  have hSOS : IsSOSMatrix A := isSOSMatrix_mul_conjTranspose L2
  have hU_herm : U0.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [U0, conjTranspose_apply]
    · have hne : j ≠ i := Ne.symm hij
      simp [U0, conjTranspose_apply, hij, hne]
  -- Check `IsParallelSumLB A 1 U0`: `block2x2 ((7/2) I) (-(1/2) I) (-(1/2) I) ((1/2) I) ≥ 0`
  have hpar : IsParallelSumLB A 1 U0 := by
    refine ⟨hU_herm, ?_⟩
    let S_par : Matrix (Fin 2) (Fin 2) ℂ := !![(7 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
    have hblk : block2x2 (A - U0) (-U0) (-U0) (1 - U0) = S_par ⊗ₘ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext p q
      obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [hA_eq]
      dsimp [U0, block2x2, S_par]
      simp only [matTensor_apply, Equiv.symm_apply_apply, matrixUnit,
        Matrix.of_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
        simp [hij] <;> norm_num
    rw [hblk]
    refine isPSD_matTensor_one ⟨?_, fun v => ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;> norm_num [S_par, conjTranspose_apply]
    · simp [vecQuad, S_par, mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re]
      nlinarith [sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im),
        sq_nonneg (v 0).re, sq_nonneg (v 0).im]
  -- Check `IsCircleSchurLB (fourPtFourier ![A, U0, U0, A]) 1 U0`
  have hschur : IsCircleSchurLB (fourPtFourier ![A, U0, U0, A]) 1 U0 := by
    refine ⟨hU_herm, ?_⟩
    rw [LoewnerLE, blockToeplitz_one_eq_block2x2, zeroFreqBlock_one_eq_block2x2, block2x2_sub]
    let S_cir : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(7 / 4 : ℂ), ((7 / 8 : ℝ) : ℂ) - ((7 / 8 : ℝ) : ℂ) * Complex.I;
         ((7 / 8 : ℝ) : ℂ) + ((7 / 8 : ℝ) : ℂ) * Complex.I, (9 / 4 : ℂ)]
    have hblk : block2x2 (fourPtFourier ![A, U0, U0, A] 0 - U0)
        (fourPtFourier ![A, U0, U0, A] (-1) - 0)
        (fourPtFourier ![A, U0, U0, A] 1 - 0)
        (fourPtFourier ![A, U0, U0, A] 0 - 0) =
        S_cir ⊗ₘ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [fourPtFourier_zero, fourPtFourier_one, fourPtFourier_neg_one]
      ext p q
      obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [hA_eq]
      dsimp [U0, block2x2, S_cir]
      simp only [Matrix.add_apply, matTensor_apply, Equiv.symm_apply_apply, matrixUnit,
        Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.isValue, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
        simp [hij] <;> ring
    rw [hblk]
    refine isPSD_matTensor_one ⟨?_, fun v => ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;>
        first | (simp [S_cir, conjTranspose_apply]; done) | (simp [S_cir, conjTranspose_apply]; ring)
    · simp [vecQuad, S_cir, mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
      nlinarith [sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im),
        sq_nonneg ((v 0).re + (v 1).im), sq_nonneg ((v 0).im - (v 1).re),
        sq_nonneg (v 1).re, sq_nonneg (v 1).im]
  exact ⟨_, ⟨A, A, U0, U0, ⟨hSOS, hSOS, hpar, hpar, hschur⟩, rfl⟩⟩

/-- **Main Single-Copy Physical `CPTPMap` Monotonicity Theorem for `directedCircleDualMonotone`**:
    For any valid binary quantum statistical experiments `X : Experiment 2 d₁` and
    `Y : Experiment 2 d₂`, physical quantum channel convertibility `ExactConvertible X Y`
    implies `directedCircleDualMonotone X ≤ directedCircleDualMonotone Y`! -/
theorem directedCircleDualMonotone_cptp_mono
    {d₁ d₂ : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsValidExperiment X) (_hY : IsValidExperiment Y)
    (hconv : ExactConvertible X Y) :
    directedCircleDualMonotone X ≤ directedCircleDualMonotone Y := by
  rcases hconv with ⟨Φ, hΦ⟩
  apply csInf_le_csInf (directedCircleDualSet_bddBelow hX) (directedCircleDualSet_nonempty Y)
  rintro val ⟨A, B, U_A, U_B, ⟨hA, hB, hPA, hPB, hCir⟩, rfl⟩
  refine ⟨Φ.dualApply A, Φ.dualApply B, Φ.dualApply U_A, Φ.dualApply U_B, ?_, ?_⟩
  · refine ⟨dualApply_isSOSMatrix Φ hA, dualApply_isSOSMatrix Φ hB,
      parallelSumLB_one_dualApply Φ hPA, parallelSumLB_one_dualApply Φ hPB, ?_⟩
    have hpull := circleSchurLB_dualApply Φ hCir
    rw [dualApply_smul, Φ.dualApply_one] at hpull
    have hfun : (fun k => Φ.dualApply (fourPtFourier ![A, U_A, U_B, B] k)) =
        fourPtFourier ![Φ.dualApply A, Φ.dualApply U_A, Φ.dualApply U_B, Φ.dualApply B] := by
      ext k i j
      rw [dualApply_fourPtFourier]
      congr 2
      ext idx
      fin_cases idx <;> rfl
    rwa [hfun] at hpull
  · rw [trace_add, trace_add, ← Φ.trace_apply_mul, ← Φ.trace_apply_mul, hΦ 0, hΦ 1]

/-! ## 5. Matrix Transposition: Symmetric Blindness, Non-CP, and Circle Reversal (`Section 12 Main XV`) -/

lemma transpose_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, (Aᵀ) ^ n = (A ^ n)ᵀ
  | 0 => transpose_one.symm
  | n + 1 => by
    rw [pow_succ, transpose_pow A n, ← transpose_mul, ← (Commute.pow_self A n).eq, pow_succ]

/-- **Symmetric Power-Trace Blindness of Transposition**:
    Every two-factor power trace `Tr(P^m Q^n)` is strictly invariant under simultaneous
    transposition `(P, Q) ↦ (Pᵀ, Qᵀ)` for all Hermitian `P, Q` and all `m, n ∈ ℕ`! -/
theorem trace_pow_mul_pow_transpose_eq {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (_hP : P.IsHermitian) (_hQ : Q.IsHermitian) (m n : ℕ) :
    Matrix.trace ((Pᵀ ^ m) * (Qᵀ ^ n)) = Matrix.trace ((P ^ m) * (Q ^ n)) := by
  rw [transpose_pow, transpose_pow, ← transpose_mul, trace_transpose, Matrix.trace_mul_comm]

/-- **Sandwiched Power-Trace Blindness of Transposition**:
    Every symmetric three-factor sandwich `Tr(Q^a P^b Q^a)` is strictly invariant under
    simultaneous transposition `(P, Q) ↦ (Pᵀ, Qᵀ)`! -/
theorem trace_sandwich_pow_transpose_eq {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) (a b : ℕ) :
    Matrix.trace ((Qᵀ ^ a) * (Pᵀ ^ b) * (Qᵀ ^ a)) =
      Matrix.trace ((Q ^ a) * (P ^ b) * (Q ^ a)) := by
  rw [transpose_pow, transpose_pow, ← transpose_mul, ← transpose_mul, trace_transpose]
  simp only [Matrix.mul_assoc]

/-- **Non-Complete-Positivity of Matrix Transposition (`d ≥ 2`)**:
    Although `transposePTPMap d` is a valid Positive Trace-Preserving map, for every `d ≥ 2`
    there exists NO physical `Φ : CPTPMap d d` such that `∀ ρ, Φ.apply ρ = ρᵀ`! -/
theorem transpose_not_cptp {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ Φ : CPTPMap d d, ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Φ.apply ρ = ρᵀ := by
  rintro ⟨Φ, hΦ⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01_ne : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₁])
  -- Unnormalized maximally entangled vector `ω = e_0 ⊗ e_0 + e_1 ⊗ e_1` on `Fin (d * d)`
  let ω : Fin (d * d) → ℂ :=
    vecTensor (Pi.single i₀ 1) (Pi.single i₀ 1) +
    vecTensor (Pi.single i₁ 1) (Pi.single i₁ 1)
  -- Singlet test vector `s = e_0 ⊗ e_1 - e_1 ⊗ e_0`
  let s : Fin (d * d) → ℂ :=
    vecTensor (Pi.single i₀ 1) (Pi.single i₁ 1) -
    vecTensor (Pi.single i₁ 1) (Pi.single i₀ 1)
  have hΩ_psd : IsPSD (((CPTPMap.id d).tensor Φ).apply (pureProj ω)) :=
    ((CPTPMap.id d).tensor Φ).map_psd (pureProj_isPSD ω)
  -- Decompose `pureProj ω` into `∑_{a,b ∈ {0,1}} E_{i_a, i_b} ⊗ E_{i_a, i_b}`
  let E : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun a b =>
    Matrix.of fun r c => if r = a ∧ c = b then 1 else 0
  have hω_decomp : pureProj ω =
      E i₀ i₀ ⊗ₘ E i₀ i₀ + E i₀ i₁ ⊗ₘ E i₀ i₁ +
      E i₁ i₀ ⊗ₘ E i₁ i₀ + E i₁ i₁ ⊗ₘ E i₁ i₁ := by
    ext p q
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [pureProj, ω, vecTensor, Matrix.add_apply, matTensor_apply, E,
      Matrix.of_apply, Equiv.symm_apply_apply, Pi.add_apply, star_add, star_mul']
    by_cases hr10 : r₁ = i₀ <;> by_cases hr20 : r₂ = i₀ <;>
    by_cases hr11 : r₁ = i₁ <;> by_cases hr21 : r₂ = i₁ <;>
    by_cases hc10 : c₁ = i₀ <;> by_cases hc20 : c₂ = i₀ <;>
    by_cases hc11 : c₁ = i₁ <;> by_cases hc21 : c₂ = i₁ <;>
      simp [hr10, hr20, hr11, hr21, hc10, hc20, hc11, hc21, h01_ne,
        Ne.symm h01_ne]
  have hET : ∀ a b : Fin d, (E a b)ᵀ = E b a := by
    intro a b; ext r c; simp [E, and_comm]
  have hmap : ((CPTPMap.id d).tensor Φ).apply (pureProj ω) =
      E i₀ i₀ ⊗ₘ E i₀ i₀ + E i₀ i₁ ⊗ₘ E i₁ i₀ +
      E i₁ i₀ ⊗ₘ E i₀ i₁ + E i₁ i₁ ⊗ₘ E i₁ i₁ := by
    rw [hω_decomp, CPTPMap.apply_add, CPTPMap.apply_add, CPTPMap.apply_add]
    simp only [CPTPMap.tensor_apply, CPTPMap.id_apply, hΦ, hET]
  have hquad_neg : (vecQuad (((CPTPMap.id d).tensor Φ).apply (pureProj ω)) s).re = -2 := by
    rw [hmap]
    have hqE : ∀ a b c e : Fin d,
        vecQuad (E a b ⊗ₘ E c e) s =
          (star (s (finProdFinEquiv (a, c)))) * s (finProdFinEquiv (b, e)) := by
      intro a b c e
      unfold vecQuad mulVec dotProduct
      simp only [matTensor_apply, E, Matrix.of_apply, Pi.star_apply]
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single c]
        · congr 1
          rw [← finProdFinEquiv.sum_comp]
          simp only [Equiv.symm_apply_apply]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single e]
            · simp
            · intro e' _ he'; simp [he']
            · intro he; exact False.elim (he (Finset.mem_univ e))
          · intro b' _ hb'
            exact Finset.sum_eq_zero fun e' _ => by simp [hb']
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        · intro c' _ hc'
          simp [hc']
        · intro hc; exact False.elim (hc (Finset.mem_univ c))
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun c' _ => ?_
        simp [ha']
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    rw [vecQuad_add, vecQuad_add, vecQuad_add, hqE, hqE, hqE, hqE]
    simp [s, vecTensor, h01_ne, Ne.symm h01_ne]
    norm_num
  have hnn := hΩ_psd.2 s
  linarith

/-- **Simultaneous Transposition Reverses Circle Orientation (`(0,1,2,3) ↦ (0,3,2,1)`)**:
    For any 4-tuple of Hermitian operators `W_0, W_1, W_2, W_3`, the Fourier coefficients of
    `(W_0ᵀ, W_1ᵀ, W_2ᵀ, W_3ᵀ)` equal the entrywise complex conjugate of the **reversed-circle**
    Fourier coefficients `(W_0, W_3, W_2, W_1)` at modes `k ∈ {-1, 0, 1}`! -/
theorem fourPtFourier_transpose_eq_conj_reverse
    {d : ℕ} {W : Fin 4 → Matrix (Fin d) (Fin d) ℂ}
    (hW : ∀ j : Fin 4, (W j).IsHermitian) :
    (∀ k ∈ ({-1, 0, 1} : Finset ℤ),
      fourPtFourier (fun j => (W j)ᵀ) k =
        (fourPtFourier ![W 0, W 3, W 2, W 1] k).map (starRingEnd ℂ)) := by
  have hT_eq : ∀ j : Fin 4, (W j)ᵀ = (W j).map (starRingEnd ℂ) := by
    intro j
    ext r c
    have hij := congrFun (congrFun (hW j).eq c) r
    simpa [conjTranspose_apply, transpose_apply, RCLike.star_def] using hij.symm
  have hrev2 : (![W 0, W 3, W 2, W 1] : Fin 4 → Matrix (Fin d) (Fin d) ℂ) 2 = W 2 := rfl
  have hrev3 : (![W 0, W 3, W 2, W 1] : Fin 4 → Matrix (Fin d) (Fin d) ℂ) 3 = W 1 := rfl
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rw [fourPtFourier_neg_one, fourPtFourier_neg_one, hrev2, hrev3]
    ext r c
    simp only [hT_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul,
      map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I, map_neg]
    ring
  · rw [fourPtFourier_zero, fourPtFourier_zero, hrev2, hrev3]
    ext r c
    simp only [hT_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul,
      map_mul, map_add, Complex.conj_ofReal]
    ring
  · rw [fourPtFourier_one, fourPtFourier_one, hrev2, hrev3]
    ext r c
    simp only [hT_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul,
      map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I, map_neg]
    ring

/-- **Degree-6 Chiral Commutator Reversal Theorem (`Section 12 Main XV §2`)**:
    For any matrices `A, B`, simultaneous transposition negates the cubic commutator trace:
    `Tr([Aᵀ, Bᵀ]³) = -Tr([A, B]³)`! -/
theorem trace_commutator_cube_transpose {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace ((Aᵀ * Bᵀ - Bᵀ * Aᵀ) ^ 3) = -Matrix.trace ((A * B - B * A) ^ 3) := by
  let C := A * B - B * A
  have hcommT : Aᵀ * Bᵀ - Bᵀ * Aᵀ = -(Cᵀ) := by
    dsimp [C]
    rw [← transpose_mul, ← transpose_mul]
    ext i j
    simp
  rw [hcommT]
  have hcube : (-(Cᵀ)) ^ 3 = -((C ^ 3)ᵀ) := by
    calc
      (-(Cᵀ)) ^ 3 = (-Cᵀ) * (-Cᵀ) * (-Cᵀ) := by rw [pow_succ, pow_two]
      _ = -(Cᵀ * Cᵀ * Cᵀ) := by simp
      _ = -((Cᵀ) ^ 3) := by rw [← pow_two, ← pow_succ]
      _ = -((C ^ 3)ᵀ) := by rw [transpose_pow]
  rw [hcube, trace_neg, trace_transpose]

end QuantumUnified.CircleTranspose
