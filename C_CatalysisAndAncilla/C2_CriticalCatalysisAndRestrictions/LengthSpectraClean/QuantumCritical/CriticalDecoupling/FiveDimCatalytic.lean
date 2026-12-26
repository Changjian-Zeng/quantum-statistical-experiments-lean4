module

public import QuantumCritical.CriticalDecoupling.RootFidelityIntertwining

/-!
# Five-Dimensional Irreducible Pair: All-Block Deficit & 1-Bit Catalytic Activation (`FiveDimCatalytic.lean`)

This module formalizes five-dimensional example in full physical `CPTPMap` generality:
1. Explicit 5-dimensional faithful, genuinely non-commuting, irreducible (trivial joint commutant)
   quantum statistical experiment pair `(X5, Y5)` with positions `D = {0, 3, 4, 5, 6}`;
2. Strict impossibility of unassisted equal-length conversion `X5^{⊗ n} → Y5^{⊗ n}` for EVERY
   `n ≥ 1`, proved via `kraus_intertwining_of_rootFidelity_eq` and the total-position `(4, 5)`
   zero-block obstruction `P_4 B_X^{⊗ n} P_5 = 0 ≠ P_4 B_Y^{⊗ n} P_5`;
3. Explicit 2D classical bit catalyst `K2` and 10D permutation + group-decoherence `CPTPMap`
   activating exact single-copy and arbitrary `n`-copy catalytic conversion
   `(X5^{⊗ n} ⊗ₑ K2) → (Y5^{⊗ n} ⊗ₑ K2)` for all `n ≥ 1`;
4. Explicit 1-copy seed channel `X5 → K2`, pinning down the exact unassisted optimal yield
   `M(X5, Y5; n) = n - 1` for EVERY `n ≥ 1` (and asymptotic rate `R = 1`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Reusable Group-Decoherence & Classical Measure-and-Prepare CPTP Builders -/

/-- Projective group-decoherence CPTP channel associated to a partition `grp : Fin d → Fin r`:
    Kraus operators are the `r` orthogonal diagonal block projections `P_g = diag(1_{grp i = g})`. -/
def groupDecohCPTP {d r : ℕ} (grp : Fin d → Fin r) : CPTPMap d d where
  r := r
  K := fun g => Matrix.diagonal (fun i => if grp i = g then (1 : ℂ) else 0)
  trace_preserving := by
    ext i j
    simp only [Matrix.sum_apply, diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (grp i)]
      · simp
      · intro g _ hg; simp [hg.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

lemma groupDecohCPTP_apply {d r : ℕ} (grp : Fin d → Fin r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (groupDecohCPTP grp).apply A =
      Matrix.of (fun i j => if grp i = grp j then A i j else 0) := by
  unfold CPTPMap.apply groupDecohCPTP
  dsimp only
  ext i j
  simp only [Matrix.sum_apply, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (grp i)]
    · simp [h]
    · intro g _ hg; simp [hg.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hgi : grp i = g
    · have hgj : grp j ≠ g := fun h2 => h (hgi.trans h2.symm)
      simp [hgi, hgj]
    · simp [hgi]

/-- Measure-in-computational-basis and prepare-diagonal-state CPTP channel from `Fin d₁` to `Fin d₂`
    given a column-stochastic transition table `P : Fin d₂ → Fin d₁ → ℝ`. -/
def measurePrepareDiagCPTP {d₁ d₂ : ℕ} (P : Fin d₂ → Fin d₁ → ℝ)
    (hnonneg : ∀ b j, 0 ≤ P b j) (hsum : ∀ j : Fin d₁, ∑ b : Fin d₂, P b j = 1) :
    CPTPMap d₁ d₂ where
  r := d₂ * d₁
  K := fun p =>
    let b := (finProdFinEquiv.symm p).1
    let j := (finProdFinEquiv.symm p).2
    Matrix.of fun r c => if r = b ∧ c = j then (Real.sqrt (P b j) : ℂ) else 0
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    ext c₁ c₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    by_cases hc : c₁ = c₂
    · subst hc
      rw [Matrix.one_apply_eq]
      have hinner : ∀ b : Fin d₂,
          (∑ j : Fin d₁, ∑ r : Fin d₂,
            star (if r = b ∧ c₁ = j then (Real.sqrt (P b j) : ℂ) else 0) *
            (if r = b ∧ c₁ = j then (Real.sqrt (P b j) : ℂ) else 0)) =
          ((P b c₁ : ℝ) : ℂ) := by
        intro b
        rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single b]
          · simp only [and_self, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
            norm_cast
            exact Real.mul_self_sqrt (hnonneg b c₁)
          · intro r _ hr; simp [hr]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro j _ hj
          exact Finset.sum_eq_zero fun r _ => by simp [hj.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [Finset.sum_congr rfl (fun b _ => hinner b)]
      norm_cast
      exact hsum c₁
    · rw [Matrix.one_apply_ne hc]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : r = b ∧ c₁ = j
      · have h2 : c₂ ≠ j := fun h2 => hc (h1.2.trans h2.symm)
        simp [h1, h2]
      · simp [h1]

lemma measurePrepareDiagCPTP_apply {d₁ d₂ : ℕ} (P : Fin d₂ → Fin d₁ → ℝ)
    (hnonneg : ∀ b j, 0 ≤ P b j) (hsum : ∀ j : Fin d₁, ∑ b : Fin d₂, P b j = 1)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (measurePrepareDiagCPTP P hnonneg hsum).apply A =
      Matrix.diagonal (fun b => ∑ j : Fin d₁, ((P b j : ℝ) : ℂ) * A j j) := by
  unfold CPTPMap.apply measurePrepareDiagCPTP
  dsimp only
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  ext r₁ r₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [diagonal_apply_eq]
    rw [Finset.sum_eq_single r₁]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [and_self, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
        rw [Finset.sum_eq_single j]
        · simp only [and_self, ↓reduceIte]
          have hsq : ((Real.sqrt (P r₁ j) : ℂ) * (Real.sqrt (P r₁ j) : ℂ)) = ((P r₁ j : ℝ) : ℂ) := by
            norm_cast; exact Real.mul_self_sqrt (hnonneg r₁ j)
          calc (Real.sqrt (P r₁ j) : ℂ) * A j j * (Real.sqrt (P r₁ j) : ℂ)
              = ((Real.sqrt (P r₁ j) : ℂ) * (Real.sqrt (P r₁ j) : ℂ)) * A j j := by ring
            _ = ((P r₁ j : ℝ) : ℂ) * A j j := by rw [hsq]
        · intro c _ hc; simp [hc]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro c _ hc; simp [hc]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
      simp [hb.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · rw [Matrix.diagonal_apply_ne _ hr]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun c _ => ?_
    by_cases h2 : r₂ = b ∧ c = j
    · have h1 : r₁ ≠ b := fun h => hr (h.trans h2.1.symm)
      simp [h1]
    · simp [h2]

/-! ## 2. Explicit 5-Dimensional Irreducible Experiments `X5` and `Y5` -/

/-- Position labels `D = {0, 3, 4, 5, 6}` on `Fin 5`. -/
def pos5 : Fin 5 → ℕ := ![0, 3, 4, 5, 6]

/-- Normalization constant `S = ∑_{d ∈ D} 4^{-d} = 4181 / 4096`. -/
def S5 : ℝ := 4181 / 4096

lemma S5_pos : 0 < S5 := by unfold S5; norm_num

/-- Scale factor `c = √(5 / S) = √(20480 / 4181)`. -/
def c5 : ℝ := Real.sqrt (5 / S5)

lemma c5_pos : 0 < c5 := Real.sqrt_pos.mpr (by unfold S5; norm_num)

lemma c5_sq : c5 * c5 = 20480 / 4181 := by
  unfold c5
  rw [Real.mul_self_sqrt (by unfold S5; norm_num)]
  unfold S5; norm_num

/-- Positive-definite diagonal Riccati operator `M5 = c5 * diag(2^{-d})`. -/
def M5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal (fun i => ((c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) : ℝ) : ℂ))

lemma isPD_M5 : IsPD M5 := by
  refine isPD_diagonal_real fun i => mul_pos c5_pos (zpow_pos (by norm_num) _)

lemma M5_inv_mul_M5 :
    Matrix.diagonal (fun i => ((c5⁻¹ * (2 : ℝ) ^ (pos5 i : ℤ) : ℝ) : ℂ)) * M5 = 1 := by
  unfold M5
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Matrix.one_apply_eq]
    have hc : c5 ≠ 0 := ne_of_gt c5_pos
    have h2 : ((2 : ℝ) ^ (pos5 i : ℤ)) * ((2 : ℝ) ^ (-(pos5 i : ℤ))) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    have hreal : (c5⁻¹ * (2 : ℝ) ^ (pos5 i : ℤ)) * (c5 * (2 : ℝ) ^ (-(pos5 i : ℤ))) = 1 := by
      calc (c5⁻¹ * (2 : ℝ) ^ (pos5 i : ℤ)) * (c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)))
          = (c5⁻¹ * c5) * ((2 : ℝ) ^ (pos5 i : ℤ) * (2 : ℝ) ^ (-(pos5 i : ℤ))) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hc, h2, mul_one]
    exact_mod_cast hreal
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Undirected path `4 - 3 - 0 - 6 - 5`, corresponding in `Fin 5` (`![0,3,4,5,6]`) to `2 - 1 - 0 - 4 - 3`. -/
def isEdgeBX (i j : Fin 5) : Bool :=
  (i == 2 && j == 1) || (i == 1 && j == 2) ||
  (i == 1 && j == 0) || (i == 0 && j == 1) ||
  (i == 0 && j == 4) || (i == 4 && j == 0) ||
  (i == 4 && j == 3) || (i == 3 && j == 4)

/-- Single undirected target edge `4 - 5`, corresponding in `Fin 5` to `2 - 3`. -/
def isEdgeBPrime (i j : Fin 5) : Bool :=
  (i == 2 && j == 3) || (i == 3 && j == 2)

/-- Second-row density matrix `B_X` of `X5`. -/
def BX5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if i = j then (1 / 5 : ℂ) else if isEdgeBX i j then (1 / 100 : ℂ) else 0

/-- Auxiliary matrix `B'` with sole edge `4 - 5`. -/
def BPrime5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if i = j then (1 / 5 : ℂ) else if isEdgeBPrime i j then (1 / 100 : ℂ) else 0

/-- Second-row density matrix `B_Y = (B_X + B') / 2` of `Y5`. -/
def BY5 : Matrix (Fin 5) (Fin 5) ℂ :=
  ((1 / 2 : ℂ)) • (BX5 + BPrime5)

/-- Explicit 5-dimensional source experiment `X^{(5)} = (M5 * B_X * M5, B_X)`. -/
def X5 : Experiment 2 5 :=
  ![M5 * BX5 * M5, BX5]

/-- Explicit 5-dimensional target experiment `Y^{(5)} = (M5 * B_Y * M5, B_Y)`. -/
def Y5 : Experiment 2 5 :=
  ![M5 * BY5 * M5, BY5]

/-- Pure rational entry formula for `M5 * B * M5`, eliminating `c5 = √(5/S5)`! -/
lemma M5_conj_apply (B : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5) :
    (M5 * B * M5) i j =
      (((20480 / 4181 : ℝ) * (2 : ℝ) ^ (-((pos5 i + pos5 j : ℕ) : ℤ)) : ℝ) : ℂ) * B i j := by
  unfold M5
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h1 : (((c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) : ℝ) : ℂ) * B i j *
      ((c5 * (2 : ℝ) ^ (-(pos5 j : ℤ)) : ℝ) : ℂ)) =
      (((c5 * c5) * ((2 : ℝ) ^ (-(pos5 i : ℤ)) * (2 : ℝ) ^ (-(pos5 j : ℤ))) : ℝ) : ℂ) * B i j := by
    push_cast; ring
  rw [h1, c5_sq]
  congr 2
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : -(pos5 i : ℤ) + -(pos5 j : ℤ) = -((pos5 i + pos5 j : ℕ) : ℤ) := by omega
  rw [hexp]

lemma isPD_BX5 : IsPD BX5 := by
  have hH : BX5.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [BX5, isEdgeBX, conjTranspose_apply]
  refine isPD_of_strictDiagDom hH (δ := 1 / 10) (by norm_num) fun i => ?_
  fin_cases i <;>
    simp [BX5, isEdgeBX, Fin.sum_univ_five] <;> norm_num

lemma isPD_BY5 : IsPD BY5 := by
  have hH : BY5.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime, conjTranspose_apply]
  refine isPD_of_strictDiagDom hH (δ := 1 / 10) (by norm_num) fun i => ?_
  fin_cases i <;>
    simp [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime, Fin.sum_univ_five] <;> norm_num

theorem isFaithful_X5 : IsFaithfulExperiment X5 := by
  intro k
  fin_cases k
  · change IsFaithfulState (M5 * BX5 * M5)
    refine ⟨isPD_conj_hermitian_inv isPD_M5.1 M5_inv_mul_M5 isPD_BX5, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, M5_conj_apply, pos5, BX5,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change IsFaithfulState BX5
    refine ⟨isPD_BX5, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, BX5, Matrix.of_apply]
    norm_num

theorem isFaithful_Y5 : IsFaithfulExperiment Y5 := by
  intro k
  fin_cases k
  · change IsFaithfulState (M5 * BY5 * M5)
    refine ⟨isPD_conj_hermitian_inv isPD_M5.1 M5_inv_mul_M5 isPD_BY5, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, M5_conj_apply, pos5, BY5, BX5,
      BPrime5, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change IsFaithfulState BY5
    refine ⟨isPD_BY5, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, BY5, BX5, BPrime5,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    norm_num

/-- Both `X5` and `Y5` are genuinely non-commuting quantum experiments! -/
theorem noncommuting_X5_and_Y5 :
    X5 0 * X5 1 ≠ X5 1 * X5 0 ∧ Y5 0 * Y5 1 ≠ Y5 1 * Y5 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    change ((M5 * BX5 * M5) * BX5) 0 1 = (BX5 * (M5 * BX5 * M5)) 0 1 at h01
    rw [Matrix.mul_apply, Matrix.mul_apply] at h01
    simp only [Fin.sum_univ_five, M5_conj_apply] at h01
    norm_num [pos5, BX5, isEdgeBX] at h01
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    change ((M5 * BY5 * M5) * BY5) 0 1 = (BY5 * (M5 * BY5 * M5)) 0 1 at h01
    rw [Matrix.mul_apply, Matrix.mul_apply] at h01
    simp only [Fin.sum_univ_five, M5_conj_apply] at h01
    norm_num [pos5, BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime] at h01

lemma diag_of_commute_M5 {A : Matrix (Fin 5) (Fin 5) ℂ} (hcomm : A * M5 = M5 * A) :
    ∀ i j : Fin 5, i ≠ j → A i j = 0 := by
  intro i j hij
  have h1 := congrFun (congrFun hcomm i) j
  unfold M5 at h1
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have hdiff : ((c5 * (2 : ℝ) ^ (-(pos5 j : ℤ)) : ℝ) : ℂ) ≠
      ((c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) : ℝ) : ℂ) := by
    intro heq
    have hr : c5 * (2 : ℝ) ^ (-(pos5 j : ℤ)) = c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) :=
      Complex.ofReal_injective heq
    have hpow : (2 : ℝ) ^ (-(pos5 j : ℤ)) = (2 : ℝ) ^ (-(pos5 i : ℤ)) :=
      mul_left_cancel₀ (ne_of_gt c5_pos) hr
    fin_cases i <;> fin_cases j <;> simp [pos5] at hij hpow <;> norm_num at hpow
  have hzero : A i j * (((c5 * (2 : ℝ) ^ (-(pos5 j : ℤ)) : ℝ) : ℂ) -
      ((c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) : ℝ) : ℂ)) = 0 := by
    calc A i j * (((c5 * (2 : ℝ) ^ (-(pos5 j : ℤ)) : ℝ) : ℂ) -
          ((c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) : ℝ) : ℂ))
        = A i j * ((c5 * (2 : ℝ) ^ (-(pos5 j : ℤ)) : ℝ) : ℂ) -
          ((c5 * (2 : ℝ) ^ (-(pos5 i : ℤ)) : ℝ) : ℂ) * A i j := by ring
      _ = 0 := sub_eq_zero.mpr h1
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hdiff)

/-- `X5` is irreducible: its joint commutant consists solely of scalar multiples of `I_5`. -/
theorem isIrreducible_X5 : IsIrreducibleExperiment X5 := by
  intro A hA
  have hAM : A * M5 = M5 * A :=
    commute_riccati_of_commute_pair (isFaithful_X5 0).1.1 isPD_BX5 isPD_M5 rfl A (hA 0) (hA 1)
  have hdiag := diag_of_commute_M5 hAM
  have hAB : A * BX5 = BX5 * A := hA 1
  have edge_eq : ∀ u v : Fin 5, BX5 u v ≠ 0 → A u u = A v v := by
    intro u v huv
    have huv_eq := congrFun (congrFun hAB u) v
    simp only [Matrix.mul_apply] at huv_eq
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v] at huv_eq
    · have hsub : (A u u - A v v) * BX5 u v = 0 := by
        calc (A u u - A v v) * BX5 u v = A u u * BX5 u v - BX5 u v * A v v := by ring
          _ = 0 := sub_eq_zero.mpr huv_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right huv)
    · intro k _ hkv; rw [hdiag k v hkv, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k _ hku; rw [hdiag u k hku.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h10 : A 1 1 = A 0 0 := edge_eq 1 0 (by simp [BX5, isEdgeBX])
  have h21 : A 2 2 = A 1 1 := edge_eq 2 1 (by simp [BX5, isEdgeBX])
  have h40 : A 4 4 = A 0 0 := edge_eq 4 0 (by simp [BX5, isEdgeBX])
  have h34 : A 3 3 = A 4 4 := edge_eq 3 4 (by simp [BX5, isEdgeBX])
  refine ⟨A 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [h10, h21, h40, h34]
  · rw [hdiag i j hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- `Y5` is irreducible: its joint commutant consists solely of scalar multiples of `I_5`. -/
theorem isIrreducible_Y5 : IsIrreducibleExperiment Y5 := by
  intro A hA
  have hAM : A * M5 = M5 * A :=
    commute_riccati_of_commute_pair (isFaithful_Y5 0).1.1 isPD_BY5 isPD_M5 rfl A (hA 0) (hA 1)
  have hdiag := diag_of_commute_M5 hAM
  have hAB : A * BY5 = BY5 * A := hA 1
  have edge_eq : ∀ u v : Fin 5, BY5 u v ≠ 0 → A u u = A v v := by
    intro u v huv
    have huv_eq := congrFun (congrFun hAB u) v
    simp only [Matrix.mul_apply] at huv_eq
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v] at huv_eq
    · have hsub : (A u u - A v v) * BY5 u v = 0 := by
        calc (A u u - A v v) * BY5 u v = A u u * BY5 u v - BY5 u v * A v v := by ring
          _ = 0 := sub_eq_zero.mpr huv_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right huv)
    · intro k _ hkv; rw [hdiag k v hkv, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k _ hku; rw [hdiag u k hku.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h10 : A 1 1 = A 0 0 := edge_eq 1 0 (by norm_num [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime])
  have h21 : A 2 2 = A 1 1 := edge_eq 2 1 (by norm_num [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime])
  have h40 : A 4 4 = A 0 0 := edge_eq 4 0 (by norm_num [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime])
  have h34 : A 3 3 = A 4 4 := edge_eq 3 4 (by norm_num [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime])
  refine ⟨A 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [h10, h21, h40, h34]
  · rw [hdiag i j hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-! ## 3. Failure of Every Unassisted Equal-Length Block `X5^{⊗ n} → Y5^{⊗ n}` (`n ≥ 1`) -/

/-- Recursive total position `d₁ + ⋯ + d_n` on `Fin (5 ^ n)`. -/
def totPos5 : (n : ℕ) → Fin (5 ^ n) → ℕ
  | 0, _ => 0
  | n + 1, p => totPos5 n (finProdFinEquiv.symm p).1 + pos5 (finProdFinEquiv.symm p).2

lemma matTensorPow_M5_eq_diag :
    ∀ n : ℕ, matTensorPow M5 n =
      Matrix.diagonal (fun p => ((c5 ^ n * (2 : ℝ) ^ (-(totPos5 n p : ℤ)) : ℝ) : ℂ))
  | 0 => by
    ext p q
    fin_cases p; fin_cases q
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = _
    simp [totPos5]
  | n + 1 => by
    change matTensorPow M5 n ⊗ₘ M5 =
      Matrix.diagonal (fun p : Fin (5 ^ n * 5) => ((c5 ^ (n + 1) * (2 : ℝ) ^ (-(totPos5 (n + 1) p : ℤ)) : ℝ) : ℂ))
    ext p q
    rw [matTensor_apply, matTensorPow_M5_eq_diag n]
    unfold M5
    by_cases hpq : p = q
    · subst hpq
      simp only [diagonal_apply_eq, totPos5]
      norm_cast
      have hcomm : c5 ^ n * (2 : ℝ) ^ (-(totPos5 n (finProdFinEquiv.symm p).1 : ℤ)) *
          (c5 * (2 : ℝ) ^ (-(pos5 (finProdFinEquiv.symm p).2 : ℤ))) =
          (c5 ^ n * c5) * ((2 : ℝ) ^ (-(totPos5 n (finProdFinEquiv.symm p).1 : ℤ)) *
            (2 : ℝ) ^ (-(pos5 (finProdFinEquiv.symm p).2 : ℤ))) := by ring
      rw [hcomm, ← pow_succ, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hz : -(totPos5 n (finProdFinEquiv.symm p).1 : ℤ) + -(pos5 (finProdFinEquiv.symm p).2 : ℤ) =
          -((totPos5 n (finProdFinEquiv.symm p).1 + pos5 (finProdFinEquiv.symm p).2 : ℕ) : ℤ) := by omega
      rw [hz]
    · rw [Matrix.diagonal_apply_ne _ hpq]
      have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
        fun h => hpq (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
      · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
          fun h2 => hne (Prod.ext h1 h2)
        rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]

/-- Total-position sector diagonal projection `P_t` on `Fin (5 ^ n)`. -/
def sectorProj5 (n t : ℕ) : Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ :=
  Matrix.diagonal (fun p => if totPos5 n p = t then (1 : ℂ) else 0)

lemma isHermitian_sectorProj5 (n t : ℕ) : (sectorProj5 n t).IsHermitian := by
  unfold sectorProj5
  rw [IsHermitian, diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun p => ?_)
  by_cases h : totPos5 n p = t <;> simp [h]

lemma sectorProj5_intertwine_of_M5_pow {n : ℕ}
    {K : Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ}
    (hinter : matTensorPow M5 n * K = K * matTensorPow M5 n) (t : ℕ) :
    sectorProj5 n t * K = K * sectorProj5 n t := by
  rw [matTensorPow_M5_eq_diag n] at hinter
  have hraw := diag_indicator_intertwine hinter (((c5 ^ n * (2 : ℝ) ^ (-(t : ℤ)) : ℝ) : ℂ))
  have hiff : ∀ p : Fin (5 ^ n),
      (((c5 ^ n * (2 : ℝ) ^ (-(totPos5 n p : ℤ)) : ℝ) : ℂ) =
       ((c5 ^ n * (2 : ℝ) ^ (-(t : ℤ)) : ℝ) : ℂ)) ↔ totPos5 n p = t := by
    intro p
    constructor
    · intro heq
      have hr : c5 ^ n * (2 : ℝ) ^ (-(totPos5 n p : ℤ)) = c5 ^ n * (2 : ℝ) ^ (-(t : ℤ)) :=
        Complex.ofReal_injective heq
      have hpow : (2 : ℝ) ^ (-(totPos5 n p : ℤ)) = (2 : ℝ) ^ (-(t : ℤ)) :=
        mul_left_cancel₀ (ne_of_gt (pow_pos c5_pos n)) hr
      have hinj : -(totPos5 n p : ℤ) = -(t : ℤ) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt) hpow
        · exact ne_of_gt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt) hpow
      omega
    · intro h; rw [h]
  have hproj_eq : Matrix.diagonal (fun p : Fin (5 ^ n) =>
      if (((c5 ^ n * (2 : ℝ) ^ (-(totPos5 n p : ℤ)) : ℝ) : ℂ) =
          ((c5 ^ n * (2 : ℝ) ^ (-(t : ℤ)) : ℝ) : ℂ)) then (1 : ℂ) else 0) =
      sectorProj5 n t := by
    unfold sectorProj5
    refine congrArg Matrix.diagonal (funext fun p => if_congr (hiff p) rfl rfl)
  rwa [hproj_eq] at hraw

lemma pos5_zero_or_ge_three (i : Fin 5) : pos5 i = 0 ∨ 3 ≤ pos5 i := by
  fin_cases i <;> simp [pos5]

lemma totPos5_zero_or_ge_three : ∀ (n : ℕ) (p : Fin (5 ^ n)), totPos5 n p = 0 ∨ 3 ≤ totPos5 n p
  | 0, _ => Or.inl rfl
  | n + 1, p => by
    dsimp only [totPos5]
    rcases totPos5_zero_or_ge_three n (finProdFinEquiv.symm p).1 with h1 | h1 <;>
    rcases pos5_zero_or_ge_three (finProdFinEquiv.symm p).2 with h2 | h2 <;> omega

lemma BX5_zero_sectors :
    ∀ (n : ℕ) (p q : Fin (5 ^ n)),
      ((totPos5 n p = 0 ∧ (totPos5 n q = 4 ∨ totPos5 n q = 5)) → matTensorPow BX5 n p q = 0) ∧
      (((totPos5 n p = 4 ∨ totPos5 n p = 5) ∧ totPos5 n q = 0) → matTensorPow BX5 n p q = 0) ∧
      ((totPos5 n p = 4 ∧ totPos5 n q = 5) → matTensorPow BX5 n p q = 0)
  | 0, p, q => by
    dsimp only [totPos5]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  | n + 1, p, q => by
    let p₁ := (finProdFinEquiv.symm p).1
    let i := (finProdFinEquiv.symm p).2
    let q₁ := (finProdFinEquiv.symm q).1
    let j := (finProdFinEquiv.symm q).2
    have ⟨ih1, ih2, ih3⟩ := BX5_zero_sectors n p₁ q₁
    have hp1_3 := totPos5_zero_or_ge_three n p₁
    have hq1_3 := totPos5_zero_or_ge_three n q₁
    have hval : matTensorPow BX5 (n + 1) p q = matTensorPow BX5 n p₁ q₁ * BX5 i j := rfl
    have hBX_0_45 : ∀ a b : Fin 5, pos5 a = 0 → (pos5 b = 4 ∨ pos5 b = 5) → BX5 a b = 0 := by
      intro a b ha hb
      fin_cases a <;> fin_cases b <;> simp [pos5, BX5, isEdgeBX] at ha hb ⊢
    have hBX_45_0 : ∀ a b : Fin 5, (pos5 a = 4 ∨ pos5 a = 5) → pos5 b = 0 → BX5 a b = 0 := by
      intro a b ha hb
      fin_cases a <;> fin_cases b <;> simp [pos5, BX5, isEdgeBX] at ha hb ⊢
    have hBX_4_5 : ∀ a b : Fin 5, pos5 a = 4 → pos5 b = 5 → BX5 a b = 0 := by
      intro a b ha hb
      fin_cases a <;> fin_cases b <;> simp [pos5, BX5, isEdgeBX] at ha hb ⊢
    have hi_3 := pos5_zero_or_ge_three i
    have hj_3 := pos5_zero_or_ge_three j
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hp0, hq45⟩
      change totPos5 n p₁ + pos5 i = 0 at hp0
      change totPos5 n q₁ + pos5 j = 4 ∨ totPos5 n q₁ + pos5 j = 5 at hq45
      rw [hval]
      have hp10 : totPos5 n p₁ = 0 := by omega
      have hi0 : pos5 i = 0 := by omega
      rcases hq1_3 with hqOneZero | hq1ge
      · have hj45 : pos5 j = 4 ∨ pos5 j = 5 := by omega
        rw [hBX_0_45 i j hi0 hj45, mul_zero]
      · rcases hj_3 with hj0 | hjge
        · have hq1_45 : totPos5 n q₁ = 4 ∨ totPos5 n q₁ = 5 := by omega
          rw [ih1 ⟨hp10, hq1_45⟩, zero_mul]
        · omega
    · rintro ⟨hp45, hq0⟩
      change totPos5 n p₁ + pos5 i = 4 ∨ totPos5 n p₁ + pos5 i = 5 at hp45
      change totPos5 n q₁ + pos5 j = 0 at hq0
      rw [hval]
      have hqOneZero : totPos5 n q₁ = 0 := by omega
      have hj0 : pos5 j = 0 := by omega
      rcases hp1_3 with hp10 | hp1ge
      · have hi45 : pos5 i = 4 ∨ pos5 i = 5 := by omega
        rw [hBX_45_0 i j hi45 hj0, mul_zero]
      · rcases hi_3 with hi0 | hige
        · have hp1_45 : totPos5 n p₁ = 4 ∨ totPos5 n p₁ = 5 := by omega
          rw [ih2 ⟨hp1_45, hqOneZero⟩, zero_mul]
        · omega
    · rintro ⟨hp4, hq5⟩
      change totPos5 n p₁ + pos5 i = 4 at hp4
      change totPos5 n q₁ + pos5 j = 5 at hq5
      rw [hval]
      rcases hp1_3 with hp10 | hp1ge <;> rcases hq1_3 with hqOneZero | hq1ge
      · have hi4 : pos5 i = 4 := by omega
        have hj5 : pos5 j = 5 := by omega
        rw [hBX_4_5 i j hi4 hj5, mul_zero]
      · rcases hj_3 with hj0 | hjge
        · have hqOneFive : totPos5 n q₁ = 5 := by omega
          rw [ih1 ⟨hp10, Or.inr hqOneFive⟩, zero_mul]
        · omega
      · rcases hi_3 with hi0 | hige
        · have hp14 : totPos5 n p₁ = 4 := by omega
          rw [ih2 ⟨Or.inl hp14, hqOneZero⟩, zero_mul]
        · omega
      · rcases hi_3 with hi0 | hige <;> rcases hj_3 with hj0 | hjge
        · have hp14 : totPos5 n p₁ = 4 := by omega
          have hqOneFive : totPos5 n q₁ = 5 := by omega
          rw [ih3 ⟨hp14, hqOneFive⟩, zero_mul]
        · omega
        · omega
        · omega

lemma sectorProj5_4_BX5_5_eq_zero (n : ℕ) :
    sectorProj5 n 4 * matTensorPow BX5 n * sectorProj5 n 5 = 0 := by
  ext p q
  unfold sectorProj5
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  by_cases hp : totPos5 n p = 4
  · by_cases hq : totPos5 n q = 5
    · simp only [hp, hq, ↓reduceIte, one_mul, mul_one]
      exact (BX5_zero_sectors n p q).2.2 ⟨hp, hq⟩
    · simp [hq]
  · simp [hp]

/-- All-zero position index `(0, ..., 0)` in `Fin (5 ^ m)`. -/
def zeroIdx5 : (m : ℕ) → Fin (5 ^ m)
  | 0 => 0
  | m + 1 => finProdFinEquiv (zeroIdx5 m, 0)

lemma totPos5_zeroIdx5 : ∀ m : ℕ, totPos5 m (zeroIdx5 m) = 0
  | 0 => rfl
  | m + 1 => by
    simp [totPos5, zeroIdx5, Equiv.symm_apply_apply, totPos5_zeroIdx5 m, pos5]

lemma BY5_pow_zeroIdx5_ne_zero : ∀ m : ℕ, matTensorPow BY5 m (zeroIdx5 m) (zeroIdx5 m) ≠ 0
  | 0 => by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ 0
    simp
  | m + 1 => by
    change (matTensorPow BY5 m ⊗ₘ BY5) (zeroIdx5 (m + 1)) (zeroIdx5 (m + 1)) ≠ 0
    rw [zeroIdx5, matTensor_apply]
    simp only [Equiv.symm_apply_apply]
    have h00 : BY5 0 0 ≠ 0 := by
      simp [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime]
    exact mul_ne_zero (BY5_pow_zeroIdx5_ne_zero m) h00

lemma sectorProj5_4_BY5_5_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    sectorProj5 n 4 * matTensorPow BY5 n * sectorProj5 n 5 ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let p : Fin (5 ^ (m + 1)) := finProdFinEquiv (zeroIdx5 m, 2)
  let q : Fin (5 ^ (m + 1)) := finProdFinEquiv (zeroIdx5 m, 3)
  intro hzero
  have hpq := congrFun (congrFun hzero p) q
  unfold sectorProj5 at hpq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hpq
  have hp4 : totPos5 (m + 1) p = 4 := by
    simp [p, totPos5, Equiv.symm_apply_apply, totPos5_zeroIdx5 m, pos5]
  have hq5 : totPos5 (m + 1) q = 5 := by
    simp [q, totPos5, Equiv.symm_apply_apply, totPos5_zeroIdx5 m, pos5]
  simp only [hp4, hq5, ↓reduceIte, one_mul, mul_one] at hpq
  change (matTensorPow BY5 m ⊗ₘ BY5) p q = 0 at hpq
  dsimp only [p, q] at hpq
  rw [matTensor_apply] at hpq
  simp only [Equiv.symm_apply_apply] at hpq
  have h23 : BY5 2 3 ≠ 0 := by
    norm_num [BY5, BX5, BPrime5, isEdgeBX, isEdgeBPrime]
  exact mul_ne_zero (BY5_pow_zeroIdx5_ne_zero m) h23 hpq

/-- **Equal root fidelity of `X5` and `Y5`**: `Tr(BX5 * M5) = Tr(BY5 * M5)`. -/
lemma rootFidelity_X5_eq_Y5 :
    Matrix.trace (BX5 * M5) = Matrix.trace (BY5 * M5) := by
  unfold M5
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Fin.sum_univ_five,
    BX5, BY5, BPrime5, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    ↓reduceIte]
  ring

/-- **five-dimensional example Theorem 1**: For EVERY block length `n ≥ 1`, unassisted equal-length conversion
    `X5^{⊗ n} → Y5^{⊗ n}` is strictly impossible! -/
theorem no_unassisted_equal_block_X5_Y5 {n : ℕ} (hn : 1 ≤ n) :
    ¬ ExactConvertible (expTensorPow X5 n) (expTensorPow Y5 n) := by
  rintro ⟨Φ, hΦ⟩
  let Mn := matTensorPow M5 n
  have hMn : IsPD Mn := isPD_matTensorPow isPD_M5 n
  have hρ₁ : IsPD (expTensorPow X5 n 1) := isPD_matTensorPow isPD_BX5 n
  have hEqE : Mn * expTensorPow X5 n 1 * Mn = expTensorPow X5 n 0 := by
    simp only [Mn, expTensorPow, X5, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [matTensorPow_mul, matTensorPow_mul]
  have hEqT : Mn * expTensorPow Y5 n 1 * Mn = expTensorPow Y5 n 0 := by
    simp only [Mn, expTensorPow, Y5, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [matTensorPow_mul, matTensorPow_mul]
  have hFidEq : (Matrix.trace (expTensorPow Y5 n 1 * Mn)).re =
      (Matrix.trace (expTensorPow X5 n 1 * Mn)).re := by
    simp only [Mn, expTensorPow, X5, Y5, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [matTensorPow_mul, matTensorPow_mul, matTensorPow_trace, matTensorPow_trace,
      rootFidelity_X5_eq_Y5]
  have hinter := kraus_intertwining_of_rootFidelity_eq hρ₁ hMn.1 hMn hEqE hEqT
    Φ (hΦ 0) (hΦ 1) hFidEq
  have hP4 := fun k => sectorProj5_intertwine_of_M5_pow (hinter k) 4
  have hP5 := fun k => sectorProj5_intertwine_of_M5_pow (hinter k) 5
  have hzeroY := zero_block_preserved_of_intertwining
    (isHermitian_sectorProj5 n 5) (isHermitian_sectorProj5 n 5)
    Φ (hΦ 1) hP4 hP5 (sectorProj5_4_BX5_5_eq_zero n)
  exact sectorProj5_4_BY5_5_ne_zero hn hzeroY

/-! ## 4. Explicit 2D Classical Catalyst `K2`, 10D Activation Channel, & Exact Yield `M(n) = n - 1` -/

/-- Explicit 2-dimensional classical bit catalyst `K = (diag(4/5, 1/5), diag(1/2, 1/2))`. -/
def K2 : Experiment 2 2 :=
  ![ Matrix.diagonal ![(4 / 5 : ℂ), (1 / 5 : ℂ)],
     Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)] ]

theorem isFaithful_K2 : IsFaithfulExperiment K2 := by
  intro i
  fin_cases i
  · change IsFaithfulState (Matrix.diagonal ![(4 / 5 : ℂ), (1 / 5 : ℂ)])
    have hd : Matrix.diagonal ![(4 / 5 : ℂ), (1 / 5 : ℂ)] =
        Matrix.diagonal (fun j : Fin 2 => ((![(4 / 5 : ℝ), (1 / 5 : ℝ)] j : ℝ) : ℂ)) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [hd]
    refine ⟨isPD_diagonal_real (fun j => by fin_cases j <;> norm_num), ?_⟩
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  · change IsFaithfulState (Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)])
    have hd : Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)] =
        Matrix.diagonal (fun j : Fin 2 => ((![(1 / 2 : ℝ), (1 / 2 : ℝ)] j : ℝ) : ℂ)) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [hd]
    refine ⟨isPD_diagonal_real (fun j => by fin_cases j <;> norm_num), ?_⟩
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num

/-- `K2` is a classical (commuting) 2-dimensional experiment. -/
theorem K2_isClassical : K2 0 * K2 1 = K2 1 * K2 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [K2]

/-- Involution on `Fin 5 × Fin 2` swapping `(3,1) ↔ (4,0)`, `(4,1) ↔ (5,0)`, `(5,1) ↔ (6,0)`,
    which in `Fin 5` indices (`![0,3,4,5,6]`) are `(1,1) ↔ (2,0)`, `(2,1) ↔ (3,0)`, `(3,1) ↔ (4,0)`. -/
def perm10Pair : Fin 5 × Fin 2 → Fin 5 × Fin 2
  | (1, 1) => (2, 0)
  | (2, 0) => (1, 1)
  | (2, 1) => (3, 0)
  | (3, 0) => (2, 1)
  | (3, 1) => (4, 0)
  | (4, 0) => (3, 1)
  | x => x

lemma perm10Pair_involutive (x : Fin 5 × Fin 2) : perm10Pair (perm10Pair x) = x := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> fin_cases b <;> rfl

/-- 10-dimensional permutation equivalence `U` on `Fin (5 * 2)`. -/
def perm10Equiv : Fin (5 * 2) ≃ Fin (5 * 2) :=
  finProdFinEquiv.symm.trans
    (({ toFun := perm10Pair
        invFun := perm10Pair
        left_inv := perm10Pair_involutive
        right_inv := perm10Pair_involutive } : Fin 5 × Fin 2 ≃ Fin 5 × Fin 2).trans finProdFinEquiv)

/-- Partition of `Fin (5 * 2)` into 8 decoherence blocks:
    `{(4,0),(5,0)}` (index `0`), `{(4,1),(5,1)}` (index `1`), and 6 singletons (`2..7`). -/
def groupOfTen (p : Fin (5 * 2)) : Fin 8 :=
  match finProdFinEquiv.symm p with
  | (2, 0) => 0
  | (3, 0) => 0
  | (2, 1) => 1
  | (3, 1) => 1
  | (0, 0) => 2
  | (0, 1) => 3
  | (1, 0) => 4
  | (1, 1) => 5
  | (4, 0) => 6
  | (4, 1) => 7

/-- Branch CPTP channel `T = Δ ∘ Φ_U` on `Fin (5 * 2)`. -/
def branchT10CPTP : CPTPMap (5 * 2) (5 * 2) :=
  (groupDecohCPTP groupOfTen).comp (CPTPMap.ofEquiv perm10Equiv)

/-- Full 10-dimensional catalytic CPTP channel `Φ = (id + T) / 2`. -/
def cat10CPTP : CPTPMap (5 * 2) (5 * 2) :=
  CPTPMap.convexComb (CPTPMap.id (5 * 2)) branchT10CPTP (1 / 2) (by norm_num) (by norm_num)

lemma branchT10CPTP_apply_X5_K2 (k : Fin 2) :
    branchT10CPTP.apply ((X5 ⊗ₑ K2) k) =
      (![M5 * BPrime5 * M5, BPrime5] : Experiment 2 5) k ⊗ₘ K2 k := by
  unfold branchT10CPTP
  rw [CPTPMap.comp_apply, groupDecohCPTP_apply, CPTPMap.ofEquiv_apply]
  have hperm_symm : ∀ x : Fin 5 × Fin 2,
      perm10Equiv.symm (finProdFinEquiv x) = finProdFinEquiv (perm10Pair x) := by
    intro x
    unfold perm10Equiv
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rfl
  fin_cases k
  · ext p q
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Fin.zero_eta, expTensor, X5, Matrix.cons_val_zero, Matrix.of_apply,
      hperm_symm, matTensor_apply, Equiv.symm_apply_apply, M5_conj_apply, groupOfTen]
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [perm10Pair, pos5, BX5, BPrime5, isEdgeBX, isEdgeBPrime, K2]
  · ext p q
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Fin.mk_one, expTensor, X5, Matrix.cons_val_one, Matrix.of_apply,
      hperm_symm, matTensor_apply, Equiv.symm_apply_apply, groupOfTen]
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [perm10Pair, BX5, BPrime5, isEdgeBX, isEdgeBPrime, K2]

/-- **Single-copy 1-bit classical catalysis**: `Φ(X5_i ⊗ K2_i) = Y5_i ⊗ K2_i` (`i = 0, 1`)! -/
theorem single_copy_catalytic_X5_Y5 : CatalyticConvertibleWith X5 Y5 K2 := by
  refine ⟨cat10CPTP, fun k => ?_⟩
  unfold cat10CPTP
  rw [CPTPMap.convexComb_apply, CPTPMap.id_apply, branchT10CPTP_apply_X5_K2]
  have hhalf : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; norm_num
  have hhalf2 : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; norm_num
  rw [hhalf, hhalf2]
  fin_cases k
  · simp only [Fin.zero_eta, expTensor, X5, Y5, Matrix.cons_val_zero]
    have hY0 : M5 * BY5 * M5 = ((1 / 2 : ℂ)) • (M5 * BX5 * M5) + ((1 / 2 : ℂ)) • (M5 * BPrime5 * M5) := by
      unfold BY5
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add]
    rw [hY0, matTensor_add_left, matTensor_smul_left, matTensor_smul_left]
  · simp only [Fin.mk_one, expTensor, X5, Y5, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hY1 : BY5 = ((1 / 2 : ℂ)) • BX5 + ((1 / 2 : ℂ)) • BPrime5 := by
      unfold BY5; rw [smul_add]
    rw [hY1, matTensor_add_left, matTensor_smul_left, matTensor_smul_left]

/-- **All-block 1-bit classical catalysis**: `(X5^{⊗ n} ⊗ₑ K2) → (Y5^{⊗ n} ⊗ₑ K2)` for ALL `n`! -/
theorem all_block_catalytic_X5_Y5 (n : ℕ) :
    CatalyticConvertibleWith (expTensorPow X5 n) (expTensorPow Y5 n) K2 :=
  catalyticConvertibleWith_tensorPow single_copy_catalytic_X5_Y5 n

/-- Transition table `P_seed : Fin 2 → Fin 5 → ℝ` preparing `K2` from one copy of `X5`:
    `t = 131667 / 162990` at `d = 0` (`j = 0`) and `s = 68952 / 162990` at `j ∈ {1, 2, 3, 4}`. -/
def seed5Table (b : Fin 2) (j : Fin 5) : ℝ :=
  let prob0 : ℝ := if j = 0 then 131667 / 162990 else 68952 / 162990
  if b = 0 then prob0 else 1 - prob0

lemma seed5Table_nonneg (b : Fin 2) (j : Fin 5) : 0 ≤ seed5Table b j := by
  fin_cases b <;> fin_cases j <;> simp [seed5Table] <;> norm_num

lemma seed5Table_sum (j : Fin 5) : ∑ b : Fin 2, seed5Table b j = 1 := by
  fin_cases j <;> simp [seed5Table, Fin.sum_univ_two]

/-- **1-copy catalyst seed channel**: `X5 → K2` via explicit measure-and-prepare CPTP channel! -/
theorem exactConvertible_X5_to_K2 : ExactConvertible X5 K2 := by
  refine ⟨measurePrepareDiagCPTP seed5Table seed5Table_nonneg seed5Table_sum, fun k => ?_⟩
  rw [measurePrepareDiagCPTP_apply]
  fin_cases k
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [X5, K2, Fin.sum_univ_five, M5_conj_apply, pos5, BX5, seed5Table] <;> norm_num
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [X5, K2, Fin.sum_univ_five, BX5, seed5Table] <;> norm_num

/-- **five-dimensional example Master Exact Yield Theorem**:
    For EVERY block length `n ≥ 1`, the exact optimal unassisted yield of `(X5, Y5)` is
    `M(X5, Y5; n) = n - 1`! -/
theorem exactMaxYield_X5_Y5 {n : ℕ} (hn : 1 ≤ n) :
    IsExactMaxYield X5 Y5 n (n - 1) := by
  have hach : ExactConvertible (expTensorPow X5 n) (expTensorPow Y5 (n - 1)) :=
    exactConvertible_pred_of_seed_and_catalytic isFaithful_K2.isValid
      exactConvertible_X5_to_K2 single_copy_catalytic_X5_Y5 n hn
  exact isExactMaxYield_pred_of_no_equal_block isFaithful_Y5.isValid hn hach
    (no_unassisted_equal_block_X5_Y5 hn)

end QuantumCritical
