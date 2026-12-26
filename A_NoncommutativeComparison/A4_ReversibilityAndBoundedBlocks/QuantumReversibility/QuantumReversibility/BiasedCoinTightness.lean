module

public import QuantumReversibility.ReversibilityRateLock

/-!
# Simultaneous Tightness of Coprime Dimension Bounds via Biased-Coin Binomial Sufficiency

This module constructs explicit finite-dimensional Kraus `CPTPMap` channels proving that the
coprime rational numerator and denominator bounds
`1 ≤ p ≤ d₁ - 1` and `1 ≤ q ≤ d₂ - 1`
in the asymptotic zero-error reversibility theorem are **simultaneously sharp** for EVERY
pair of coprime positive integers `(p, q)` (`p, q ≥ 1`, `Nat.Coprime p q`):

1. **Biased-Coin Binary Quantum Experiment `biasedCoinExp u`**:
   Two full-rank `2 × 2` diagonal density matrices `diag(u, 1 - u)` and `diag(1 - u, u)`
   for any bias parameter `u ∈ (0, 1)` with `u ≠ 1 / 2`.
2. **Binomial Sufficient-Statistic Quantum Experiment `binomialExp u p`** (dimension `p + 1`):
   Two full-rank `(p + 1) × (p + 1)` diagonal density matrices encoding the Hamming-weight
   binomial distributions `C(p, k) u^k (1 - u)^{p - k}` and `C(p, k) (1 - u)^k u^{p - k}`.
3. **General-`p` Explicit Kraus Quantum Channels (`p ≥ 1` arbitrary)**:
   - `hammingCompressCPTP p : CPTPMap (2 ^ p) (p + 1)`: coherent decoherence + Hamming-shell
     aggregation mapping `(biasedCoinExp u)^{⊗ p}` exactly onto `binomialExp u p`;
   - `hammingReconstructCPTP p : CPTPMap (p + 1) (2 ^ p)`: conditional uniform shell preparation
     with normalized Kraus amplitudes `1 / √C(p, k)` mapping `binomialExp u p` back onto
     `(biasedCoinExp u)^{⊗ p}` with zero error on both hypotheses!
4. **Simultaneous Dimension-Bound Tightness Master Theorem
   (`coprime_dimension_bound_simultaneous_tightness`)**:
   For arbitrary `u ∈ (0, 1)` (`u ≠ 1 / 2`) and arbitrary coprime `p, q ≥ 1`, the full-rank
   experiments `E₁ = binomialExp u p` (dimension `d₁ = p + 1`) and `E₂ = binomialExp u q`
   (dimension `d₂ = q + 1`) satisfy exact unassisted bidirectional CPTP interconvertibility
   `E₁^{⊗ q} ↔ E₂^{⊗ p}`, exact asymptotic rate `R(E₁ → E₂) = R_cat(E₁ → E₂) = p / q`,
   lossless round-trip product `R(E₁ → E₂) * R(E₂ → E₁) = 1`, and simultaneous saturation
   `p = d₁ - 1` and `q = d₂ - 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumReversibility

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Biased-Coin Experiment and Recursive Hamming-Shell Combinatorics on `Fin (2 ^ p)` -/

/-- Full-rank biased-coin 2-hypothesis qubit diagonal experiment `(diag(u, 1-u), diag(1-u, u))`. -/
def biasedCoinExp (u : ℝ) : QuantumExperiment 2 2 :=
  ![ Matrix.diagonal ![(u : ℂ), ((1 - u : ℝ) : ℂ)],
     Matrix.diagonal ![((1 - u : ℝ) : ℂ), (u : ℂ)] ]

lemma biasedCoinExp_isFaithful {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    IsFaithfulExperiment (biasedCoinExp u) := by
  intro s
  fin_cases s
  · change IsFaithfulState (biasedCoinExp u 0)
    let p0 : Fin 2 → ℝ := ![u, 1 - u]
    have hpos : ∀ i : Fin 2, 0 < p0 i := by
      intro i; fin_cases i <;> dsimp [p0] <;> linarith
    have hsum : ∑ i : Fin 2, p0 i = 1 := by
      simp [Fin.sum_univ_two, p0]
    have heq : biasedCoinExp u 0 = Matrix.diagonal (fun i => (p0 i : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [biasedCoinExp, p0]
    rw [heq]
    exact isFaithfulState_diagonal p0 hpos hsum
  · change IsFaithfulState (biasedCoinExp u 1)
    let p1 : Fin 2 → ℝ := ![1 - u, u]
    have hpos : ∀ i : Fin 2, 0 < p1 i := by
      intro i; fin_cases i <;> dsimp [p1] <;> linarith
    have hsum : ∑ i : Fin 2, p1 i = 1 := by
      simp [Fin.sum_univ_two, p1]
    have heq : biasedCoinExp u 1 = Matrix.diagonal (fun i => (p1 i : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [biasedCoinExp, p1]
    rw [heq]
    exact isFaithfulState_diagonal p1 hpos hsum

/-- Number of `0`-outcomes ("heads") in a `p`-copy index `x : Fin (2 ^ p)` recursively aligned
    with `matTensorPow` (`2 ^ (p + 1) = 2 ^ p * 2` via `finProdFinEquiv`). -/
def headsCount : (p : ℕ) → Fin (2 ^ p) → ℕ
  | 0 => fun _ => 0
  | p + 1 => fun x =>
    headsCount p (finProdFinEquiv.symm x).1 +
      if (finProdFinEquiv.symm x).2 = 0 then 1 else 0

lemma headsCount_le : ∀ (p : ℕ) (x : Fin (2 ^ p)), headsCount p x ≤ p
  | 0, _ => le_refl 0
  | p + 1, x => by
    unfold headsCount
    have ih := headsCount_le p (finProdFinEquiv.symm x).1
    split_ifs <;> omega

/-- Hamming weight bundled as an element of `Fin (p + 1)`. -/
def headsCountFin (p : ℕ) (x : Fin (2 ^ p)) : Fin (p + 1) :=
  ⟨headsCount p x, Nat.lt_succ_of_le (headsCount_le p x)⟩

/-- Kronecker product of two diagonal matrices is diagonal. -/
lemma matTensor_diagonal {d₁ d₂ : ℕ} (f : Fin d₁ → ℂ) (g : Fin d₂ → ℂ) :
    Matrix.diagonal f ⊗ₘ Matrix.diagonal g =
      Matrix.diagonal (fun p : Fin (d₁ * d₂) =>
        f (finProdFinEquiv.symm p).1 * g (finProdFinEquiv.symm p).2) := by
  ext p q
  rw [matTensor_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [Matrix.diagonal_apply_ne _ hpq]
    have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
      fun h => hpq (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]

/-- Exact diagonal closed form of `(diag(a, b))^{⊗ p}` on `Fin (2 ^ p)` for all `p : ℕ`. -/
theorem matTensorPow_diagonal_two (a b : ℂ) :
    ∀ p : ℕ, matTensorPow (Matrix.diagonal ![a, b]) p =
      Matrix.diagonal (fun x : Fin (2 ^ p) =>
        a ^ (headsCount p x) * b ^ (p - headsCount p x))
  | 0 => by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [matTensorPow, headsCount]
    · simp [matTensorPow, Matrix.one_apply_ne hxy, Matrix.diagonal_apply_ne _ hxy]
  | p + 1 => by
    change matTensorPow (Matrix.diagonal ![a, b]) p ⊗ₘ Matrix.diagonal ![a, b] = _
    rw [matTensorPow_diagonal_two a b p, matTensor_diagonal]
    congr 1
    ext x
    let x₁ := (finProdFinEquiv.symm x).1
    have hle : headsCount p x₁ ≤ p := headsCount_le p x₁
    have hhc : headsCount (p + 1) x =
        headsCount p x₁ + if (finProdFinEquiv.symm x).2 = 0 then 1 else 0 := rfl
    rw [hhc]
    change a ^ headsCount p x₁ * b ^ (p - headsCount p x₁) *
        ![a, b] (finProdFinEquiv.symm x).2 = _
    generalize hx₂_eq : (finProdFinEquiv.symm x).2 = x₂
    by_cases hx0 : x₂ = 0
    · subst hx0
      simp only [↓reduceIte, Matrix.cons_val_zero]
      have hsub : p + 1 - (headsCount p x₁ + 1) = p - headsCount p x₁ := by omega
      rw [hsub, pow_succ]
      ring
    · have hx1 : x₂ = 1 := by
        rcases x₂ with ⟨v, hv⟩
        cases v with
        | zero => exact False.elim (hx0 rfl)
        | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' =>
            exact False.elim (Nat.not_lt_zero v''
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))
      subst hx1
      simp only [hx0, ↓reduceIte, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hsub : p + 1 - headsCount p x₁ = (p - headsCount p x₁) + 1 :=
        Nat.succ_sub hle
      rw [hsub, pow_succ]
      ring

/-- Exact binomial cardinality `|{x ∈ Fin (2 ^ p) | headsCount p x = k}| = C(p, k)` for all `p, k : ℕ`. -/
theorem card_headsCount_eq :
    ∀ (p k : ℕ),
      (Finset.univ.filter (fun x : Fin (2 ^ p) => headsCount p x = k)).card = Nat.choose p k
  | 0, 0 => by simp [headsCount]
  | 0, k + 1 => by
    rw [Nat.choose_zero_succ]
    simp [headsCount]
  | p + 1, k => by
    -- Biject Fin (2 ^ (p + 1)) with Fin (2 ^ p) × Fin 2 via finProdFinEquiv
    have hcard_prod :
        (Finset.univ.filter (fun x : Fin (2 ^ (p + 1)) => headsCount (p + 1) x = k)).card =
        (Finset.univ.filter (fun q : Fin (2 ^ p) × Fin 2 =>
          (headsCount p q.1 + if q.2 = 0 then 1 else 0) = k)).card := by
      refine Finset.card_bij (fun x _ => finProdFinEquiv.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        exact finProdFinEquiv.symm.injective h
      · intro q hq
        let x : Fin (2 ^ (p + 1)) := finProdFinEquiv q
        refine ⟨x, ?_, finProdFinEquiv.symm_apply_apply q⟩
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change (headsCount p (finProdFinEquiv.symm x).1 +
          if (finProdFinEquiv.symm x).2 = 0 then 1 else 0) = k
        have hsym : finProdFinEquiv.symm x = q := finProdFinEquiv.symm_apply_apply q
        rw [hsym]
        exact hq.2
    rw [hcard_prod]
    -- Split Fin 2 into q.2 = 0 and q.2 = 1
    let S0 : Finset (Fin (2 ^ p) × Fin 2) :=
      Finset.univ.filter (fun q => q.2 = 0 ∧ headsCount p q.1 + 1 = k)
    let S1 : Finset (Fin (2 ^ p) × Fin 2) :=
      Finset.univ.filter (fun q => q.2 = 1 ∧ headsCount p q.1 = k)
    have hunion :
        Finset.univ.filter (fun q : Fin (2 ^ p) × Fin 2 =>
          (headsCount p q.1 + if q.2 = 0 then 1 else 0) = k) = S0 ∪ S1 := by
      ext ⟨x₁, x₂⟩
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases x₂ <;> simp
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]
      intro q _ h0 h1
      have : (0 : Fin 2) = 1 := h0.1.symm.trans h1.1
      exact absurd this (by decide)
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcard1 : S1.card = Nat.choose p k := by
      rw [← card_headsCount_eq p k]
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.2
      · intro q₁ hq₁ q₂ hq₂ h1
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        exact Prod.ext h1 (hq₁.1.trans hq₂.1.symm)
      · intro x₁ hx₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
        refine ⟨(x₁, 1), ?_, rfl⟩
        simp [S1, hx₁]
    cases k with
    | zero =>
      have hS0_empty : S0 = ∅ := by
        ext q
        simp [S0]
      rw [hS0_empty, Finset.card_empty, zero_add, hcard1, Nat.choose_zero_right,
        Nat.choose_zero_right]
    | succ k' =>
      have hcard0 : S0.card = Nat.choose p k' := by
        rw [← card_headsCount_eq p k']
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          omega
        · intro q₁ hq₁ q₂ hq₂ h1
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          exact Prod.ext h1 (hq₁.1.trans hq₂.1.symm)
        · intro x₁ hx₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
          refine ⟨(x₁, 0), ?_, rfl⟩
          simp [S0, hx₁]
      rw [hcard0, hcard1, Nat.choose_succ_succ]

lemma card_headsCountFin_eq (p : ℕ) (k : Fin (p + 1)) :
    (Finset.univ.filter (fun x : Fin (2 ^ p) => headsCountFin p x = k)).card =
      Nat.choose p k.1 := by
  have heq : (Finset.univ.filter (fun x : Fin (2 ^ p) => headsCountFin p x = k)) =
      (Finset.univ.filter (fun x : Fin (2 ^ p) => headsCount p x = k.1)) := by
    ext x
    simp [headsCountFin, Fin.ext_iff]
  rw [heq, card_headsCount_eq]

lemma choose_headsCountFin_pos (p : ℕ) (k : Fin (p + 1)) :
    0 < Nat.choose p k.1 :=
  Nat.choose_pos (Nat.le_of_lt_succ k.2)

/-! ## 2. Binomial Sufficient-Statistic Quantum Experiment `Y^{(p)}` (Dimension `p + 1`) -/

/-- `(p + 1)`-dimensional diagonal quantum statistical experiment encoding the sufficient
    Hamming-weight binomial distribution of `p` i.i.d. copies of `biasedCoinExp u`. -/
def binomialExp (u : ℝ) (p : ℕ) : QuantumExperiment 2 (p + 1) :=
  ![ Matrix.diagonal (fun k : Fin (p + 1) =>
       (Nat.choose p k.1 : ℂ) * (u : ℂ) ^ k.1 * ((1 - u : ℝ) : ℂ) ^ (p - k.1)),
     Matrix.diagonal (fun k : Fin (p + 1) =>
       (Nat.choose p k.1 : ℂ) * ((1 - u : ℝ) : ℂ) ^ k.1 * (u : ℂ) ^ (p - k.1)) ]

lemma binomial_prob_sum_one (a b : ℝ) (hab : a + b = 1) (p : ℕ) :
    ∑ k : Fin (p + 1), (Nat.choose p k.1 : ℝ) * a ^ k.1 * b ^ (p - k.1) = 1 := by
  have hpow : (a + b) ^ p = 1 := by rw [hab, one_pow]
  rw [add_pow] at hpow
  rw [← hpow, Fin.sum_univ_eq_sum_range (fun m => (Nat.choose p m : ℝ) * a ^ m * b ^ (p - m)) (p + 1)]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem binomialExp_isFaithful {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (p : ℕ) :
    IsFaithfulExperiment (binomialExp u p) := by
  have h1u : 0 < 1 - u := by linarith
  intro s
  fin_cases s
  · change IsFaithfulState (binomialExp u p 0)
    let prob0 : Fin (p + 1) → ℝ :=
      fun k => (Nat.choose p k.1 : ℝ) * u ^ k.1 * (1 - u) ^ (p - k.1)
    have hpos : ∀ k : Fin (p + 1), 0 < prob0 k := fun k => by
      dsimp [prob0]
      have hc : (0 : ℝ) < (Nat.choose p k.1 : ℝ) := by
        exact_mod_cast choose_headsCountFin_pos p k
      positivity
    have hsum : ∑ k : Fin (p + 1), prob0 k = 1 :=
      binomial_prob_sum_one u (1 - u) (by ring) p
    have heq : binomialExp u p 0 = Matrix.diagonal (fun k => (prob0 k : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [binomialExp, prob0]
      · simp [binomialExp, hij]
    rw [heq]
    exact isFaithfulState_diagonal prob0 hpos hsum
  · change IsFaithfulState (binomialExp u p 1)
    let prob1 : Fin (p + 1) → ℝ :=
      fun k => (Nat.choose p k.1 : ℝ) * (1 - u) ^ k.1 * u ^ (p - k.1)
    have hpos : ∀ k : Fin (p + 1), 0 < prob1 k := fun k => by
      dsimp [prob1]
      have hc : (0 : ℝ) < (Nat.choose p k.1 : ℝ) := by
        exact_mod_cast choose_headsCountFin_pos p k
      positivity
    have hsum : ∑ k : Fin (p + 1), prob1 k = 1 :=
      binomial_prob_sum_one (1 - u) u (by ring) p
    have heq : binomialExp u p 1 = Matrix.diagonal (fun k => (prob1 k : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [binomialExp, prob1]
      · simp [binomialExp, hij]
    rw [heq]
    exact isFaithfulState_diagonal prob1 hpos hsum

theorem binomialExp_isNontrivial {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hne : u ≠ 1 / 2)
    {p : ℕ} (hp : 1 ≤ p) :
    IsNontrivialExperiment (binomialExp u p) := by
  refine ⟨0, 1, fun heq => ?_⟩
  let kp : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hentry := congrFun (congrFun heq kp) kp
  simp only [binomialExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
    kp, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hentry
  have hreal : u ^ p = (1 - u) ^ p := by
    have hre := congrArg Complex.re hentry
    have h1 : ((u : ℂ) ^ p).re = u ^ p := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : (((1 - u : ℝ) : ℂ) ^ p).re = (1 - u) ^ p := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rwa [h1, h2] at hre
  have hp_ne : p ≠ 0 := by omega
  have hu_eq : u = 1 - u :=
    (pow_left_inj₀ (le_of_lt hu0) (by linarith) hp_ne).mp hreal
  apply hne
  linarith

/-! ## 3. Explicit General-`p` Hamming Compression and Conditional Uniform Reconstruction CPTPs -/

/-- **Hamming-Weight Compression Quantum Channel** `CPTPMap (2 ^ p) (p + 1)`:
    Kraus operators `K_x = |headsCountFin(x)⟩⟨x|` (`x ∈ Fin (2 ^ p)`) project onto the
    computational basis and aggregate bitstrings by Hamming weight. -/
def hammingCompressCPTP (p : ℕ) : CPTPMap (2 ^ p) (p + 1) where
  r := 2 ^ p
  K := fun x => Matrix.of fun k y => if k = headsCountFin p x ∧ y = x then 1 else 0
  trace_preserving := by
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Finset.sum_eq_single y₁]
      · rw [Finset.sum_eq_single (headsCountFin p y₁)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x _ hx
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hx.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hx1 : y₁ = x
      · subst hx1; simp [Ne.symm hy]
      · simp [hx1]

lemma hammingCompressCPTP_apply_diagonal (p : ℕ) (g : Fin (2 ^ p) → ℂ) :
    (hammingCompressCPTP p).apply (Matrix.diagonal g) =
      Matrix.diagonal (fun k : Fin (p + 1) =>
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ p) => headsCountFin p x = k), g x) := by
  unfold CPTPMap.apply hammingCompressCPTP
  dsimp only
  ext k₁ k₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  have hsingle : ∀ x : Fin (2 ^ p),
      (∑ z : Fin (2 ^ p),
        (∑ y : Fin (2 ^ p),
          (if k₁ = headsCountFin p x ∧ y = x then (1 : ℂ) else 0) * Matrix.diagonal g y z) *
        star (if k₂ = headsCountFin p x ∧ z = x then (1 : ℂ) else 0)) =
      if k₁ = headsCountFin p x ∧ k₂ = headsCountFin p x then g x else 0 := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · by_cases h1 : k₁ = headsCountFin p x <;> by_cases h2 : k₂ = headsCountFin p x <;>
          simp [h1, h2]
      · intro y _ hy; simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro z _ hz; simp [hz]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hsingle]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [Matrix.diagonal_apply_eq, and_self]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : k₁ = headsCountFin p x <;> simp [h, eq_comm]
  · rw [Matrix.diagonal_apply_ne _ hk]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : k₁ = headsCountFin p x
    · have h2 : k₂ ≠ headsCountFin p x := fun h2 => hk (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

/-- **General-`p` Exact Compression Theorem**: `hammingCompressCPTP p` maps
    `(biasedCoinExp u)^{⊗ p}` onto `binomialExp u p` simultaneously on both rows! -/
theorem exactConvertible_coin_pow_to_binomial (u : ℝ) (p : ℕ) :
    ExactConvertible (expTensorPow (biasedCoinExp u) p) (binomialExp u p) := by
  refine ⟨hammingCompressCPTP p, fun s => ?_⟩
  fin_cases s
  · change (hammingCompressCPTP p).apply (matTensorPow (biasedCoinExp u 0) p) = binomialExp u p 0
    unfold biasedCoinExp
    simp only [Matrix.cons_val_zero]
    rw [matTensorPow_diagonal_two, hammingCompressCPTP_apply_diagonal]
    unfold binomialExp
    simp only [Matrix.cons_val_zero]
    congr 1
    ext k
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ p) => headsCountFin p x = k),
        (u : ℂ) ^ headsCount p x * ((1 - u : ℝ) : ℂ) ^ (p - headsCount p x) =
        (u : ℂ) ^ k.1 * ((1 - u : ℝ) : ℂ) ^ (p - k.1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, headsCountFin, Fin.ext_iff] at hx
      rw [hx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_headsCountFin_eq, nsmul_eq_mul,
      mul_assoc]
  · change (hammingCompressCPTP p).apply (matTensorPow (biasedCoinExp u 1) p) = binomialExp u p 1
    unfold biasedCoinExp
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [matTensorPow_diagonal_two, hammingCompressCPTP_apply_diagonal]
    unfold binomialExp
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    ext k
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ p) => headsCountFin p x = k),
        ((1 - u : ℝ) : ℂ) ^ headsCount p x * (u : ℂ) ^ (p - headsCount p x) =
        ((1 - u : ℝ) : ℂ) ^ k.1 * (u : ℂ) ^ (p - k.1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, headsCountFin, Fin.ext_iff] at hx
      rw [hx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_headsCountFin_eq, nsmul_eq_mul,
      mul_assoc]

/-- Normalized shell amplitude `(1 / √C(p, k))` for conditional uniform bitstring preparation. -/
def shellAmplitude (p : ℕ) (k : Fin (p + 1)) : ℂ :=
  (((Real.sqrt (Nat.choose p k.1 : ℝ))⁻¹ : ℝ) : ℂ)

lemma star_shellAmplitude_mul_self (p : ℕ) (k : Fin (p + 1)) :
    star (shellAmplitude p k) * shellAmplitude p k = ((Nat.choose p k.1 : ℂ))⁻¹ := by
  have hc_pos : (0 : ℝ) < (Nat.choose p k.1 : ℝ) := by
    exact_mod_cast choose_headsCountFin_pos p k
  unfold shellAmplitude
  rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (le_of_lt hc_pos), Complex.ofReal_inv, Complex.ofReal_natCast]

lemma shellAmplitude_mul_star_self (p : ℕ) (k : Fin (p + 1)) :
    shellAmplitude p k * star (shellAmplitude p k) = ((Nat.choose p k.1 : ℂ))⁻¹ := by
  rw [mul_comm, star_shellAmplitude_mul_self]

/-- **Conditional Uniform Shell-Reconstruction Quantum Channel** `CPTPMap (p + 1) (2 ^ p)`:
    Kraus operators `K_x = C(p, headsCountFin(x))^{-1/2} |x⟩⟨headsCountFin(x)|` (`x ∈ Fin (2 ^ p)`)
    uniformly sample a bitstring conditional on the observed Hamming weight `k`. -/
def hammingReconstructCPTP (p : ℕ) : CPTPMap (p + 1) (2 ^ p) where
  r := 2 ^ p
  K := fun x => Matrix.of fun y k =>
    if y = x ∧ k = headsCountFin p x then shellAmplitude p k else 0
  trace_preserving := by
    ext k₁ k₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hinner : ∀ x : Fin (2 ^ p),
        (∑ y : Fin (2 ^ p),
          star (if y = x ∧ k₁ = headsCountFin p x then shellAmplitude p k₁ else 0) *
            (if y = x ∧ k₂ = headsCountFin p x then shellAmplitude p k₂ else 0)) =
        if k₁ = headsCountFin p x ∧ k₂ = headsCountFin p x then
          star (shellAmplitude p k₁) * shellAmplitude p k₂
        else 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · by_cases h1 : k₁ = headsCountFin p x <;> by_cases h2 : k₂ = headsCountFin p x <;>
          simp [h1, h2]
      · intro y _ hy; simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, and_self, star_shellAmplitude_mul_self]
      have hrw : (∑ x : Fin (2 ^ p),
          if k₁ = headsCountFin p x then ((Nat.choose p k₁.1 : ℂ))⁻¹ else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ p) => headsCountFin p x = k₁),
          ((Nat.choose p k₁.1 : ℂ))⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : k₁ = headsCountFin p x <;> simp [h, eq_comm]
      rw [hrw, Finset.sum_const, card_headsCountFin_eq, nsmul_eq_mul]
      have hne : (Nat.choose p k₁.1 : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (choose_headsCountFin_pos p k₁)
      exact mul_inv_cancel₀ hne
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : k₁ = headsCountFin p x
      · have h2 : k₂ ≠ headsCountFin p x := fun h2 => hk (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]

lemma hammingReconstructCPTP_apply_diagonal (p : ℕ) (h : Fin (p + 1) → ℂ) :
    (hammingReconstructCPTP p).apply (Matrix.diagonal h) =
      Matrix.diagonal (fun y : Fin (2 ^ p) =>
        h (headsCountFin p y) * ((Nat.choose p (headsCountFin p y).1 : ℂ))⁻¹) := by
  unfold CPTPMap.apply hammingReconstructCPTP
  dsimp only
  ext y₁ y₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  have hsingle : ∀ x : Fin (2 ^ p),
      (∑ k' : Fin (p + 1),
        (∑ k : Fin (p + 1),
          (if y₁ = x ∧ k = headsCountFin p x then shellAmplitude p k else 0) *
            Matrix.diagonal h k k') *
        star (if y₂ = x ∧ k' = headsCountFin p x then shellAmplitude p k' else 0)) =
      if y₁ = x ∧ y₂ = x then
        h (headsCountFin p x) * ((Nat.choose p (headsCountFin p x).1 : ℂ))⁻¹
      else 0 := by
    intro x
    rw [Finset.sum_eq_single (headsCountFin p x)]
    · rw [Finset.sum_eq_single (headsCountFin p x)]
      · by_cases h1 : y₁ = x <;> by_cases h2 : y₂ = x
        · simp only [h1, h2, and_self, ↓reduceIte, Matrix.diagonal_apply_eq]
          calc shellAmplitude p (headsCountFin p x) * h (headsCountFin p x) *
              star (shellAmplitude p (headsCountFin p x))
            _ = h (headsCountFin p x) *
                (shellAmplitude p (headsCountFin p x) *
                  star (shellAmplitude p (headsCountFin p x))) := by ring
            _ = h (headsCountFin p x) * ((Nat.choose p (headsCountFin p x).1 : ℂ))⁻¹ := by
                rw [shellAmplitude_mul_star_self]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · intro k _ hk; simp [hk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k' _ hk'; simp [hk']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hsingle]
  by_cases hy : y₁ = y₂
  · subst hy
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single y₁]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · rw [Matrix.diagonal_apply_ne _ hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : y₁ = x
    · subst h1; simp [Ne.symm hy]
    · simp [h1]

/-- **General-`p` Exact Reconstruction Theorem**: `hammingReconstructCPTP p` maps
    `binomialExp u p` back onto `(biasedCoinExp u)^{⊗ p}` simultaneously on both rows! -/
theorem exactConvertible_binomial_to_coin_pow (u : ℝ) (p : ℕ) :
    ExactConvertible (binomialExp u p) (expTensorPow (biasedCoinExp u) p) := by
  refine ⟨hammingReconstructCPTP p, fun s => ?_⟩
  fin_cases s
  · change (hammingReconstructCPTP p).apply (binomialExp u p 0) =
      matTensorPow (biasedCoinExp u 0) p
    unfold binomialExp biasedCoinExp
    simp only [Matrix.cons_val_zero]
    rw [hammingReconstructCPTP_apply_diagonal, matTensorPow_diagonal_two]
    congr 1
    ext y
    have hne : (Nat.choose p (headsCountFin p y).1 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (choose_headsCountFin_pos p (headsCountFin p y))
    have hval : (headsCountFin p y).1 = headsCount p y := rfl
    calc (Nat.choose p (headsCountFin p y).1 : ℂ) * (u : ℂ) ^ (headsCountFin p y).1 *
          ((1 - u : ℝ) : ℂ) ^ (p - (headsCountFin p y).1) *
          ((Nat.choose p (headsCountFin p y).1 : ℂ))⁻¹
      _ = ((Nat.choose p (headsCountFin p y).1 : ℂ) *
            ((Nat.choose p (headsCountFin p y).1 : ℂ))⁻¹) *
          ((u : ℂ) ^ (headsCountFin p y).1 *
            ((1 - u : ℝ) : ℂ) ^ (p - (headsCountFin p y).1)) := by ring
      _ = (u : ℂ) ^ headsCount p y * ((1 - u : ℝ) : ℂ) ^ (p - headsCount p y) := by
          rw [mul_inv_cancel₀ hne, one_mul, hval]
  · change (hammingReconstructCPTP p).apply (binomialExp u p 1) =
      matTensorPow (biasedCoinExp u 1) p
    unfold binomialExp biasedCoinExp
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hammingReconstructCPTP_apply_diagonal, matTensorPow_diagonal_two]
    congr 1
    ext y
    have hne : (Nat.choose p (headsCountFin p y).1 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (choose_headsCountFin_pos p (headsCountFin p y))
    have hval : (headsCountFin p y).1 = headsCount p y := rfl
    calc (Nat.choose p (headsCountFin p y).1 : ℂ) * ((1 - u : ℝ) : ℂ) ^ (headsCountFin p y).1 *
          (u : ℂ) ^ (p - (headsCountFin p y).1) *
          ((Nat.choose p (headsCountFin p y).1 : ℂ))⁻¹
      _ = ((Nat.choose p (headsCountFin p y).1 : ℂ) *
            ((Nat.choose p (headsCountFin p y).1 : ℂ))⁻¹) *
          (((1 - u : ℝ) : ℂ) ^ (headsCountFin p y).1 *
            (u : ℂ) ^ (p - (headsCountFin p y).1)) := by ring
      _ = ((1 - u : ℝ) : ℂ) ^ headsCount p y * (u : ℂ) ^ (p - headsCount p y) := by
          rw [mul_inv_cancel₀ hne, one_mul, hval]

/-! ## 4. Simultaneous Dimension-Bound Tightness Master Theorem for Arbitrary Coprime `(p, q)` -/

/-- Exact bidirectional CPTP interconversion `(binomialExp u p)^{⊗ q} ↔ (binomialExp u q)^{⊗ p}`
    via the common `p * q`-copy biased-coin experiment `(biasedCoinExp u)^{⊗ (p * q)}`. -/
theorem binomialExp_block_interconversion (u : ℝ) (p q : ℕ) :
    ExactConvertible (expTensorPow (binomialExp u p) q) (expTensorPow (binomialExp u q) p) ∧
    ExactConvertible (expTensorPow (binomialExp u q) p) (expTensorPow (binomialExp u p) q) := by
  have forward_pq : ∀ (a b : ℕ),
      ExactConvertible (expTensorPow (binomialExp u a) b)
        (expTensorPow (binomialExp u b) a) := by
    intro a b
    exact ((exactConvertible_binomial_to_coin_pow u a).tensorPow b).trans <|
      (exactConvertible_expTensorPow_mul (biasedCoinExp u) a b).trans <|
        (exactConvertible_expTensorPow_congr (biasedCoinExp u) (Nat.mul_comm a b)).trans <|
          (exactConvertible_expTensorPow_mul_symm (biasedCoinExp u) b a).trans <|
            (exactConvertible_coin_pow_to_binomial u b).tensorPow a
  exact ⟨forward_pq p q, forward_pq q p⟩

/-- **Simultaneous Coprime Dimension-Bound Tightness Master Theorem**:
    For every bias `u ∈ (0, 1)` (`u ≠ 1 / 2`) and every pair of coprime positive integers
    `p, q ≥ 1` (`Nat.Coprime p q`), there exist full-rank non-trivial binary quantum statistical
    experiments `E₁` on Hilbert space dimension `d₁ = p + 1` and `E₂` on dimension `d₂ = q + 1`
    such that:
    1. `E₁^{⊗ q}` and `E₂^{⊗ p}` are mutually exactly convertible via unassisted CPTP channels;
    2. Both unassisted and same-support catalytic asymptotic rates satisfy
       `R(E₁ → E₂) = R_cat(E₁ → E₂) = p / q` and `R(E₂ → E₁) = R_cat(E₂ → E₁) = q / p`,
       with lossless round-trip product `R(E₁ → E₂) * R(E₂ → E₁) = 1`;
    3. Both numerator and denominator simultaneously attain the tight dimension upper bounds
       `p = d₁ - 1` and `q = d₂ - 1`. -/
theorem coprime_dimension_bound_simultaneous_tightness
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hne : u ≠ 1 / 2)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ∃ (d₁ d₂ : ℕ) (E₁ : QuantumExperiment 2 d₁) (E₂ : QuantumExperiment 2 d₂),
      d₁ = p + 1 ∧ d₂ = q + 1 ∧
      Nat.Coprime p q ∧
      p = d₁ - 1 ∧ q = d₂ - 1 ∧
      IsFaithfulExperiment E₁ ∧ IsFaithfulExperiment E₂ ∧
      IsNontrivialExperiment E₁ ∧ IsNontrivialExperiment E₂ ∧
      ExactConvertible (expTensorPow E₁ q) (expTensorPow E₂ p) ∧
      ExactConvertible (expTensorPow E₂ p) (expTensorPow E₁ q) ∧
      asymptoticRate E₁ E₂ = (p : ℝ) / (q : ℝ) ∧
      asymptoticRateCatalytic E₁ E₂ = (p : ℝ) / (q : ℝ) ∧
      asymptoticRate E₂ E₁ = (q : ℝ) / (p : ℝ) ∧
      asymptoticRate E₁ E₂ * asymptoticRate E₂ E₁ = 1 := by
  let E₁ : QuantumExperiment 2 (p + 1) := binomialExp u p
  let E₂ : QuantumExperiment 2 (q + 1) := binomialExp u q
  have hf1 : IsFaithfulExperiment E₁ := binomialExp_isFaithful hu0 hu1 p
  have hf2 : IsFaithfulExperiment E₂ := binomialExp_isFaithful hu0 hu1 q
  have hnt1 : IsNontrivialExperiment E₁ := binomialExp_isNontrivial hu0 hu1 hne hp
  have hnt2 : IsNontrivialExperiment E₂ := binomialExp_isNontrivial hu0 hu1 hne hq
  obtain ⟨h12, h21⟩ := binomialExp_block_interconversion u p q
  obtain ⟨hR12, hC12, hR21, _, hprod, _⟩ :=
    block_interconversion_rate_lock hf1 hf2 hnt1 hp hq h12 h21
  exact ⟨p + 1, q + 1, E₁, E₂, rfl, rfl, hcop, rfl, rfl,
    hf1, hf2, hnt1, hnt2, h12, h21, hR12, hC12, hR21, hprod⟩

end QuantumReversibility
