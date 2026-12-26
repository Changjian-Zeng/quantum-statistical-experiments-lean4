module

public import CatalystCenterPetz.StarAlgebraBlockDecomp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# CPTP Combinators, Cesaro Channel Fixed Points, and Finite-Sample Faithful State Preparation

This module provides three foundational building blocks for the fixed-catalyst center reduction:

1. **Explicit Finite-Kraus `CPTPMap` Combinators**:
   - Index-equivalence unitary channels (`equivCPTP`), trace-to-scalar and constant-state
     preparation channels (`traceToOneCPTP`, `constStateCPTP`), tensor-power splitting and
     block-grouping channels (`splitTensorPowEquiv`, `mulTensorPowEquiv`, `dropCopiesCPTP`),
     and orthogonal projective measurement-and-prepare channels (`measurePrepareOrthCPTP`).
2. **Cesaro Compactness Fixed-Point Theorem for Finite-Dimensional CPTP Channels
   (`exists_cptp_fixed_density_matrix`)**:
   - Every `W : CPTPMap d d` (`d > 0`) admits at least one trace-one positive semidefinite fixed
     point `π` (`IsDensityMatrix π` and `W.apply π = π`).
3. **Finite-Sample Disjoint-Block Frequency Test & Perturbed Matrix Inverse Preparation
   (`exists_finite_sample_faithful_prep_cptp`)**:
   - Given any finite set `T` of pairwise distinct density matrices `{X_i}_{i ∈ T}` on `ℂ^{d₁}`
     and any family of faithful density matrices `{π_i}_{i ∈ T}` on `ℂ^{d_π}` (`d_π > 0`),
     there exists `n₀ ≥ 1` and a single common channel `Φ : CPTPMap (d₁ ^ n₀) d_π` such that
     `∀ i ∈ T, Φ.apply (matTensorPow (X i) n₀) = π i`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate

/-! ## 1. Explicit Finite-Kraus `CPTPMap` Combinators -/

/-- Unitary permutation matrix `U_e : Fin d₂ × Fin d₁` associated with `e : Fin d₁ ≃ Fin d₂`,
    defined by `(U_e)_{a, b} = if a = e b then 1 else 0`. -/
def equivPermMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : Matrix (Fin d₂) (Fin d₁) ℂ :=
  Matrix.of fun a b => if a = e b then 1 else 0

lemma equivPermMat_conj_mul_self {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) :
    (equivPermMat e)ᴴ * (equivPermMat e) = 1 := by
  ext b₁ b₂
  simp only [equivPermMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Matrix.one_apply_eq, Finset.sum_eq_single (e b₁)]
    · simp
    · intro a _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne hb]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = e b₁
    · subst ha
      have hne : e b₁ ≠ e b₂ := fun h => hb (e.injective h)
      simp [hne]
    · simp [ha]

lemma equivPermMat_mul_conj_self {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) :
    (equivPermMat e) * (equivPermMat e)ᴴ = 1 := by
  ext a₁ a₂
  simp only [equivPermMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Matrix.one_apply_eq, Finset.sum_eq_single (e.symm a₁)]
    · simp
    · intro b _ hne
      have hab : a₁ ≠ e b := fun h => hne ((e.symm_apply_eq.mpr h).symm)
      simp [hab]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : a₁ = e b
    · subst hb
      simp [Ne.symm ha]
    · simp [hb]

/-- Single-Kraus unitary reindexing channel `Φ_e : CPTPMap d₁ d₂` induced by `e : Fin d₁ ≃ Fin d₂`. -/
def equivCPTP {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : CPTPMap d₁ d₂ where
  r := 1
  K := fun _ => equivPermMat e
  trace_preserving := by
    rw [Fin.sum_univ_one]
    exact equivPermMat_conj_mul_self e

lemma equivCPTP_apply_entry {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) (a₁ a₂ : Fin d₂) :
    (equivCPTP e).apply M a₁ a₂ = M (e.symm a₁) (e.symm a₂) := by
  unfold CPTPMap.apply equivCPTP
  rw [Fin.sum_univ_one]
  simp only [equivPermMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm a₂)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e.symm a₁)]
    · simp
    · intro b _ hne
      have hab : a₁ ≠ e b := fun h => hne ((e.symm_apply_eq.mpr h).symm)
      simp [hab]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro b _ hne
    have hab : a₂ ≠ e b := fun h => hne ((e.symm_apply_eq.mpr h).symm)
    simp [hab]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma equivCPTP_trans_apply {n₁ n₂ n₃ : ℕ} (e₁ : Fin n₁ ≃ Fin n₂) (e₂ : Fin n₂ ≃ Fin n₃)
    (M : Matrix (Fin n₁) (Fin n₁) ℂ) :
    (equivCPTP (e₁.trans e₂)).apply M = (equivCPTP e₂).apply ((equivCPTP e₁).apply M) := by
  ext i j
  rw [equivCPTP_apply_entry, equivCPTP_apply_entry, equivCPTP_apply_entry]
  rfl

lemma equivCPTP_refl_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (equivCPTP (Equiv.refl (Fin n))).apply M = M := by
  ext i j
  rw [equivCPTP_apply_entry]
  rfl

lemma equivCPTP_symm_comp_apply {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (equivCPTP e.symm).apply ((equivCPTP e).apply M) = M := by
  ext i j
  rw [equivCPTP_apply_entry, equivCPTP_apply_entry]
  simp

/-- Trace channel `Tr : CPTPMap d₁ 1` mapping `ρ ↦ (Tr ρ) • 1`. -/
def traceToOneCPTP (d₁ : ℕ) : CPTPMap d₁ 1 where
  r := d₁
  K := fun x => Matrix.of fun _ j => if j = x then 1 else 0
  trace_preserving := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Fin.sum_univ_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hix : i = x
      · subst hix; simp [Ne.symm hij]
      · simp [hix]

lemma traceToOneCPTP_apply {d₁ : ℕ} (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (traceToOneCPTP d₁).apply M = (Matrix.trace M) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext a b
  have ha : a = 0 := Subsingleton.elim a 0
  have hb : b = 0 := Subsingleton.elim b 0
  subst ha; subst hb
  unfold CPTPMap.apply traceToOneCPTP
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro y _ hne; simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Canonical index equivalence `Fin (d * 1) ≃ Fin d` sending `finProdFinEquiv (i, 0) ↦ i`. -/
def finMulOneEquiv (d : ℕ) : Fin (d * 1) ≃ Fin d :=
  finProdFinEquiv.symm.trans
    { toFun := fun p => p.1
      invFun := fun i => (i, ⟨0, Nat.one_pos⟩)
      left_inv := fun ⟨_, j⟩ => Prod.ext rfl (Fin.ext (Nat.lt_one_iff.mp j.2)).symm
      right_inv := fun _ => rfl }

/-- Constant-state replacement channel `Φ(ρ) = (Tr ρ) • σ : CPTPMap d₁ d₂` for any density matrix `σ`. -/
def constStateCPTP (d₁ : ℕ) {d₂ : ℕ} (σ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ : IsDensityMatrix σ) : CPTPMap d₁ d₂ :=
  (equivCPTP (finMulOneEquiv d₂)).comp
    ((prependStateCPTP σ hσ 1).comp (traceToOneCPTP d₁))

lemma constStateCPTP_apply {d₁ d₂ : ℕ} (σ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ : IsDensityMatrix σ) (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (constStateCPTP d₁ σ hσ).apply M = (Matrix.trace M) • σ := by
  unfold constStateCPTP
  rw [CPTPMap.comp_apply, CPTPMap.comp_apply, traceToOneCPTP_apply, prependStateCPTP_apply]
  ext i j
  rw [equivCPTP_apply_entry]
  have hi : (finMulOneEquiv d₂).symm i = finProdFinEquiv (i, ⟨0, Nat.one_pos⟩) := rfl
  have hj : (finMulOneEquiv d₂).symm j = finProdFinEquiv (j, ⟨0, Nat.one_pos⟩) := rfl
  rw [hi, hj, matTensor_apply]
  simp only [Equiv.symm_apply_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact mul_comm _ _

/-- Canonical index equivalence `Fin ((a * b) * c) ≃ Fin (a * (b * c))` reassociating `⊗ₘ`. -/
def tensorAssocEquiv (a b c : ℕ) : Fin ((a * b) * c) ≃ Fin (a * (b * c)) :=
  finProdFinEquiv.symm.trans
    (((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans
      (Equiv.prodAssoc (Fin a) (Fin b) (Fin c))).trans
      (((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv))

lemma equivCPTP_tensorAssocEquiv_apply {a b c : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (C : Matrix (Fin c) (Fin c) ℂ) :
    (equivCPTP (tensorAssocEquiv a b c)).apply ((A ⊗ₘ B) ⊗ₘ C) = A ⊗ₘ (B ⊗ₘ C) := by
  ext p q
  rw [equivCPTP_apply_entry]
  rcases hp1 : finProdFinEquiv.symm p with ⟨ia, pbc⟩
  rcases hp2 : finProdFinEquiv.symm pbc with ⟨ib, ic⟩
  rcases hq1 : finProdFinEquiv.symm q with ⟨ja, qbc⟩
  rcases hq2 : finProdFinEquiv.symm qbc with ⟨jb, jc⟩
  have hp : p = finProdFinEquiv (ia, finProdFinEquiv (ib, ic)) := by
    have h1 : finProdFinEquiv (ib, ic) = pbc := by
      rw [← hp2, Equiv.apply_symm_apply]
    rw [h1, ← hp1, Equiv.apply_symm_apply]
  have hq : q = finProdFinEquiv (ja, finProdFinEquiv (jb, jc)) := by
    have h1 : finProdFinEquiv (jb, jc) = qbc := by
      rw [← hq2, Equiv.apply_symm_apply]
    rw [h1, ← hq1, Equiv.apply_symm_apply]
  subst hp; subst hq
  have hsymm : ∀ (x : Fin a) (y : Fin b) (z : Fin c),
      (tensorAssocEquiv a b c).symm (finProdFinEquiv (x, finProdFinEquiv (y, z))) =
        finProdFinEquiv (finProdFinEquiv (x, y), z) := by
    intro x y z
    apply (tensorAssocEquiv a b c).injective
    rw [Equiv.apply_symm_apply]
    dsimp [tensorAssocEquiv, Equiv.prodAssoc]
    simp
  rw [hsymm ia ib ic, hsymm ja jb jc]
  simp only [matTensor_apply, Equiv.symm_apply_apply, mul_assoc]

/-- Canonical index equivalence `Fin (a₁ * b₁) ≃ Fin (a₂ * b₂)` from component equivalences. -/
def tensorCongrEquiv {a₁ a₂ b₁ b₂ : ℕ} (ea : Fin a₁ ≃ Fin a₂) (eb : Fin b₁ ≃ Fin b₂) :
    Fin (a₁ * b₁) ≃ Fin (a₂ * b₂) :=
  finProdFinEquiv.symm.trans ((ea.prodCongr eb).trans finProdFinEquiv)

lemma equivCPTP_tensorCongrEquiv_apply {a₁ a₂ b₁ b₂ : ℕ}
    (ea : Fin a₁ ≃ Fin a₂) (eb : Fin b₁ ≃ Fin b₂)
    (A : Matrix (Fin a₁) (Fin a₁) ℂ) (B : Matrix (Fin b₁) (Fin b₁) ℂ) :
    (equivCPTP (tensorCongrEquiv ea eb)).apply (A ⊗ₘ B) =
      (equivCPTP ea).apply A ⊗ₘ (equivCPTP eb).apply B := by
  ext p q
  rw [equivCPTP_apply_entry]
  rcases hp1 : finProdFinEquiv.symm p with ⟨ia, ib⟩
  rcases hq1 : finProdFinEquiv.symm q with ⟨ja, jb⟩
  have hp : p = finProdFinEquiv (ia, ib) := by rw [← hp1, Equiv.apply_symm_apply]
  have hq : q = finProdFinEquiv (ja, jb) := by rw [← hq1, Equiv.apply_symm_apply]
  subst hp; subst hq
  have hsymm : ∀ (x : Fin a₂) (y : Fin b₂),
      (tensorCongrEquiv ea eb).symm (finProdFinEquiv (x, y)) =
        finProdFinEquiv (ea.symm x, eb.symm y) := by
    intro x y
    apply (tensorCongrEquiv ea eb).injective
    rw [Equiv.apply_symm_apply]
    dsimp [tensorCongrEquiv]
    simp
  rw [hsymm ia ib, hsymm ja jb, matTensor_apply, matTensor_apply]
  simp only [Equiv.symm_apply_apply, equivCPTP_apply_entry]

/-- Auxiliary reindexing identity for `matTensorPow` under equality of exponents. -/
lemma equivCPTP_finCongr_matTensorPow {d m₁ m₂ : ℕ} (h : m₁ = m₂)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (equivCPTP (finCongr (congrArg (fun t => d ^ t) h))).apply (matTensorPow A m₁) =
      matTensorPow A m₂ := by
  subst h
  exact equivCPTP_refl_apply _

/-- Tensor-power addition index equivalence `Fin (d ^ (a + b)) ≃ Fin (d ^ a * d ^ b)`
    intertwining `matTensorPow A (a + b)` with `matTensorPow A a ⊗ₘ matTensorPow A b`. -/
def splitTensorPowEquiv (d a : ℕ) : (b : ℕ) → Fin (d ^ (a + b)) ≃ Fin (d ^ a * d ^ b)
  | 0 =>
    ((finCongr (congrArg (fun t => d ^ t) (Nat.add_zero a))).trans
      (finMulOneEquiv (d ^ a)).symm).trans
      (finCongr (congrArg (fun t => d ^ a * t) (Nat.pow_zero d).symm))
  | b + 1 =>
    (((finCongr (by rw [Nat.add_succ, Nat.pow_succ])).trans
      (tensorCongrEquiv (splitTensorPowEquiv d a b) (Equiv.refl (Fin d)))).trans
      (tensorAssocEquiv (d ^ a) (d ^ b) d)).trans
      (finCongr (congrArg (fun t => d ^ a * t) (Nat.pow_succ d b).symm))

private lemma splitTensorPow_zero_aux {n₁ n₂ k : ℕ} (h1 : n₁ = n₂) (h2 : k = 1)
    (B : Matrix (Fin n₁) (Fin n₁) ℂ) (C : Matrix (Fin n₂) (Fin n₂) ℂ)
    (hBC : ∀ i j : Fin n₂, B ((finCongr h1).symm i) ((finCongr h1).symm j) = C i j)
    (M0 : Matrix (Fin k) (Fin k) ℂ) (hM0 : ∀ u v : Fin k, M0 u v = 1) :
    (equivCPTP (((finCongr h1).trans (finMulOneEquiv n₂).symm).trans
      (finCongr (congrArg (fun t => n₂ * t) h2.symm)))).apply B = C ⊗ₘ M0 := by
  subst h1; subst h2
  ext p q
  have hl : (equivCPTP (((finCongr rfl).trans (finMulOneEquiv n₁).symm).trans
      (finCongr rfl))).apply B p q =
      B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 := by
    rw [equivCPTP_apply_entry]
    rfl
  have hr : (C ⊗ₘ M0) p q = C (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 := by
    rw [matTensor_apply, hM0, mul_one]
  rw [hl, hr]
  exact hBC (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1

lemma equivCPTP_splitTensorPowEquiv_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (a : ℕ) :
    ∀ b : ℕ,
      (equivCPTP (splitTensorPowEquiv d a b)).apply (matTensorPow A (a + b)) =
        matTensorPow A a ⊗ₘ matTensorPow A b
  | 0 => by
    refine splitTensorPow_zero_aux (congrArg (fun t => d ^ t) (Nat.add_zero a)) (Nat.pow_zero d)
      (matTensorPow A (a + 0)) (matTensorPow A a) (fun i j => rfl) (matTensorPow A 0) ?_
    intro u v
    have huv : u = v := by
      apply Fin.ext
      have hu : (u : ℕ) < 1 := Nat.pow_zero d ▸ u.2
      have hv : (v : ℕ) < 1 := Nat.pow_zero d ▸ v.2
      omega
    rw [huv]
    exact Matrix.one_apply_eq v
  | b + 1 => by
    unfold splitTensorPowEquiv
    rw [equivCPTP_trans_apply, equivCPTP_trans_apply, equivCPTP_trans_apply]
    have hcast : (equivCPTP (finCongr (by rw [Nat.add_succ, Nat.pow_succ]))).apply
        (matTensorPow A (a + (b + 1))) = matTensorPow A (a + b) ⊗ₘ A := by
      ext i j
      rw [equivCPTP_apply_entry]
      rfl
    rw [hcast, equivCPTP_tensorCongrEquiv_apply, equivCPTP_splitTensorPowEquiv_apply A a b,
        equivCPTP_refl_apply, equivCPTP_tensorAssocEquiv_apply]
    ext i j
    rw [equivCPTP_apply_entry]
    rfl

lemma equivCPTP_splitTensorPowEquiv_symm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (a b : ℕ) :
    (equivCPTP (splitTensorPowEquiv d a b).symm).apply (matTensorPow A a ⊗ₘ matTensorPow A b) =
      matTensorPow A (a + b) := by
  rw [← equivCPTP_splitTensorPowEquiv_apply A a b]
  exact equivCPTP_symm_comp_apply _ _

/-- Tensor-power multiplication equivalence `Fin (d ^ (n * k)) ≃ Fin ((d ^ n) ^ k)`
    intertwining `matTensorPow A (n * k)` with `matTensorPow (matTensorPow A n) k`. -/
def mulTensorPowEquiv (d n : ℕ) : (k : ℕ) → Fin (d ^ (n * k)) ≃ Fin ((d ^ n) ^ k)
  | 0 => finCongr (by simp)
  | k + 1 =>
    (finCongr (congrArg (fun t => d ^ t) (Nat.mul_succ n k))).trans
      (((splitTensorPowEquiv d (n * k) n).trans
        (tensorCongrEquiv (mulTensorPowEquiv d n k) (Equiv.refl (Fin (d ^ n))))).trans
        (finCongr (Nat.pow_succ (d ^ n) k).symm))

lemma equivCPTP_mulTensorPowEquiv_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∀ k : ℕ,
      (equivCPTP (mulTensorPowEquiv d n k)).apply (matTensorPow A (n * k)) =
        matTensorPow (matTensorPow A n) k
  | 0 => by
    unfold mulTensorPowEquiv
    ext i j
    rw [equivCPTP_apply_entry]
    have hij : i = j := Fin.ext (by
      have hi : (i : ℕ) < 1 := by simpa using i.2
      have hj : (j : ℕ) < 1 := by simpa using j.2
      omega)
    subst hij
    have hlhs : matTensorPow A (n * 0)
        ((finCongr (by simp) : Fin (d ^ (n * 0)) ≃ Fin ((d ^ n) ^ 0)).symm i)
        ((finCongr (by simp) : Fin (d ^ (n * 0)) ≃ Fin ((d ^ n) ^ 0)).symm i) = 1 :=
      Matrix.one_apply_eq _
    have hrhs : matTensorPow (matTensorPow A n) 0 i i = 1 :=
      Matrix.one_apply_eq _
    rw [hlhs, hrhs]
  | k + 1 => by
    unfold mulTensorPowEquiv
    rw [equivCPTP_trans_apply, equivCPTP_trans_apply, equivCPTP_trans_apply,
        equivCPTP_finCongr_matTensorPow (Nat.mul_succ n k) A,
        equivCPTP_splitTensorPowEquiv_apply, equivCPTP_tensorCongrEquiv_apply,
        equivCPTP_mulTensorPowEquiv_apply A n k, equivCPTP_refl_apply]
    ext i j
    rw [equivCPTP_apply_entry]
    rfl

/-- CPTP channel discarding `m - m'` trailing tensor copies (`m' ≤ m`):
    maps `A^{⊗ m} ↦ A^{⊗ m'}` for every trace-one matrix `A`. -/
def dropCopiesCPTP (d : ℕ) {m' m : ℕ} (hle : m' ≤ m) : CPTPMap (d ^ m) (d ^ m') :=
  (partialTraceRightCPTP (d ^ m') (d ^ (m - m'))).comp
    ((equivCPTP (splitTensorPowEquiv d m' (m - m'))).comp
      (equivCPTP (finCongr (congrArg (fun t => d ^ t) (Nat.add_sub_of_le hle).symm))))

lemma dropCopiesCPTP_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (htr : Matrix.trace A = 1)
    {m' m : ℕ} (hle : m' ≤ m) :
    (dropCopiesCPTP d hle).apply (matTensorPow A m) = matTensorPow A m' := by
  unfold dropCopiesCPTP
  rw [CPTPMap.comp_apply, CPTPMap.comp_apply,
      equivCPTP_finCongr_matTensorPow (Nat.add_sub_of_le hle).symm A,
      equivCPTP_splitTensorPowEquiv_apply, partialTraceRightCPTP_apply,
      partialTraceRight_matTensor, matTensorPow_trace, htr, one_pow, one_smul]

/-- Individual Kraus matrix `K_{b, x, a}` of an orthogonal projective measure-and-prepare channel. -/
def measurePrepareKrausMat {s d_in d_out : ℕ}
    (E : Fin s → Matrix (Fin d_in) (Fin d_in) ℂ)
    (σ : Fin s → Matrix (Fin d_out) (Fin d_out) ℂ)
    (hσ : ∀ b : Fin s, IsDensityMatrix (σ b))
    (b : Fin s) (x : Fin d_in) (a : Fin d_out) :
    Matrix (Fin d_out) (Fin d_in) ℂ :=
  Matrix.of fun i j =>
    ((Real.sqrt ((hσ b).1.1.eigenvalues a) : ℝ) : ℂ) *
      (hσ b).1.1.eigenvectorUnitary.1 i a * E b x j

/-- Orthogonal projective measure-and-prepare channel `Φ(ρ) = ∑ b, Tr(E_b * ρ) • σ_b`
    for a family of orthogonal projections `{E_b}_{b ∈ Fin s}` with `∑ b, E_b = 1`
    and density matrices `{σ_b}_{b ∈ Fin s}` on `ℂ^{d_out}`. -/
def measurePrepareOrthCPTP {s d_in d_out : ℕ}
    (E : Fin s → Matrix (Fin d_in) (Fin d_in) ℂ)
    (hE_orth : ∀ b : Fin s, IsOrthProj (E b))
    (hE_sum : ∑ b : Fin s, E b = 1)
    (σ : Fin s → Matrix (Fin d_out) (Fin d_out) ℂ)
    (hσ : ∀ b : Fin s, IsDensityMatrix (σ b)) :
    CPTPMap d_in d_out where
  r := s * (d_in * d_out)
  K := fun idx =>
    let p1 := finProdFinEquiv.symm idx
    let p2 := finProdFinEquiv.symm p1.2
    measurePrepareKrausMat E σ hσ p1.1 p2.1 p2.2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hblock : ∀ b : Fin s,
        (∑ pq : Fin (d_in * d_out),
          (measurePrepareKrausMat E σ hσ b (finProdFinEquiv.symm pq).1
            (finProdFinEquiv.symm pq).2)ᴴ *
          measurePrepareKrausMat E σ hσ b (finProdFinEquiv.symm pq).1
            (finProdFinEquiv.symm pq).2) = E b := by
      intro b
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      let V_b : Matrix (Fin d_out) (Fin d_out) ℂ := (hσ b).1.1.eigenvectorUnitary.1
      let ev_b : Fin d_out → ℝ := (hσ b).1.1.eigenvalues
      have hVhV : V_bᴴ * V_b = 1 := conj_mul_eigenvectorUnitary (hσ b).1.1
      have hev_nn : ∀ a : Fin d_out, 0 ≤ ev_b a := (hσ b).1.eigenvalues_nonneg
      have hsum_ev : (∑ a : Fin d_out, (ev_b a : ℂ)) = 1 := by
        have htr := (hσ b).2
        conv_lhs at htr => rw [← spectral_decomp (hσ b).1.1]
        rw [Matrix.trace_mul_cycle V_b _ V_bᴴ, hVhV, Matrix.one_mul,
            Matrix.trace_diagonal] at htr
        exact htr
      have hinner : ∀ (x : Fin d_in) (a : Fin d_out) (j₁ j₂ : Fin d_in),
          ((measurePrepareKrausMat E σ hσ b x a)ᴴ *
            measurePrepareKrausMat E σ hσ b x a) j₁ j₂ =
          (ev_b a : ℂ) * ((E b)ᴴ j₁ x * E b x j₂) := by
        intro x a j₁ j₂
        have hcol : (∑ i : Fin d_out, (starRingEnd ℂ) (V_b i a) * V_b i a) = 1 := by
          have haa := congrFun (congrFun hVhV a) a
          simpa [Matrix.mul_apply, conjTranspose_apply] using haa
        have hsq : ((Real.sqrt (ev_b a) : ℝ) : ℂ) * ((Real.sqrt (ev_b a) : ℝ) : ℂ) =
            (ev_b a : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nn a)]
        simp only [measurePrepareKrausMat, Matrix.mul_apply, conjTranspose_apply,
          Matrix.of_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
        calc
          (∑ i : Fin d_out,
            (((Real.sqrt (ev_b a) : ℝ) : ℂ) * (starRingEnd ℂ) (V_b i a) *
              (starRingEnd ℂ) (E b x j₁)) *
            (((Real.sqrt (ev_b a) : ℝ) : ℂ) * V_b i a * E b x j₂))
              = ((((Real.sqrt (ev_b a) : ℝ) : ℂ) * ((Real.sqrt (ev_b a) : ℝ) : ℂ)) *
                  (∑ i : Fin d_out, (starRingEnd ℂ) (V_b i a) * V_b i a)) *
                  ((starRingEnd ℂ) (E b x j₁) * E b x j₂) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = (ev_b a : ℂ) * ((E b)ᴴ j₁ x * E b x j₂) := by
                rw [hsq, hcol, mul_one, conjTranspose_apply, RCLike.star_def]
      ext j₁ j₂
      simp only [Matrix.sum_apply, hinner]
      simp_rw [← Finset.sum_mul, hsum_ev, one_mul]
      change ((E b)ᴴ * E b) j₁ j₂ = E b j₁ j₂
      rw [(hE_orth b).1.eq, (hE_orth b).2]
    simp_rw [hblock]
    exact hE_sum

lemma measurePrepareOrthCPTP_apply {s d_in d_out : ℕ}
    (E : Fin s → Matrix (Fin d_in) (Fin d_in) ℂ)
    (hE_orth : ∀ b : Fin s, IsOrthProj (E b))
    (hE_sum : ∑ b : Fin s, E b = 1)
    (σ : Fin s → Matrix (Fin d_out) (Fin d_out) ℂ)
    (hσ : ∀ b : Fin s, IsDensityMatrix (σ b))
    (M : Matrix (Fin d_in) (Fin d_in) ℂ) :
    (measurePrepareOrthCPTP E hE_orth hE_sum σ hσ).apply M =
      ∑ b : Fin s, (Matrix.trace (E b * M)) • σ b := by
  unfold CPTPMap.apply measurePrepareOrthCPTP
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  let V_b : Matrix (Fin d_out) (Fin d_out) ℂ := (hσ b).1.1.eigenvectorUnitary.1
  let ev_b : Fin d_out → ℝ := (hσ b).1.1.eigenvalues
  have hev_nn : ∀ a : Fin d_out, 0 ≤ ev_b a := (hσ b).1.eigenvalues_nonneg
  have hterm : ∀ (x : Fin d_in) (a : Fin d_out) (i₁ i₂ : Fin d_out),
      (measurePrepareKrausMat E σ hσ b x a * M *
        (measurePrepareKrausMat E σ hσ b x a)ᴴ) i₁ i₂ =
      ((E b * M * (E b)ᴴ) x x) *
        (V_b i₁ a * (ev_b a : ℂ) * (starRingEnd ℂ) (V_b i₂ a)) := by
    intro x a i₁ i₂
    have hsq : ((Real.sqrt (ev_b a) : ℝ) : ℂ) * ((Real.sqrt (ev_b a) : ℝ) : ℂ) = (ev_b a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nn a)]
    simp only [measurePrepareKrausMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def, map_mul, Complex.conj_ofReal]
    rw [← hsq]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => by ring
  ext i₁ i₂
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Matrix.sum_apply, hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · change Matrix.trace (E b * M * (E b)ᴴ) = Matrix.trace (E b * M)
    rw [(hE_orth b).1.eq, Matrix.trace_mul_cycle (E b) M (E b), (hE_orth b).2]
  · conv_rhs => rw [← spectral_decomp (hσ b).1.1]
    change (∑ a : Fin d_out, V_b i₁ a * (ev_b a : ℂ) * (starRingEnd ℂ) (V_b i₂ a)) =
      (V_b * Matrix.diagonal (fun a => (ev_b a : ℂ)) * V_bᴴ) i₁ i₂
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [conjTranspose_apply, RCLike.star_def]

/-! ## 2. Cesaro Compactness Fixed-Point Theorem for CPTP Channels -/

private lemma tendsto_sum_finset_complex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Maximally mixed density matrix `(1 / d) • I` for `0 < d`. -/
lemma isDensityMatrix_maximally_mixed {d : ℕ} (hd : 0 < d) :
    IsDensityMatrix ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨(isPSD_one d).smul_real (inv_nonneg.mpr (le_of_lt hd_pos_real)), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  simp [Complex.ofReal_inv, hd_ne]

/-- Entrywise bound for any density matrix `ρ`: `‖ρ i j‖ ≤ 1`. -/
lemma norm_entry_le_one_of_isDensityMatrix {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (i j : Fin d) :
    ‖ρ i j‖ ≤ 1 := by
  have hhs_le : hsNormSq ρ ≤ 1 := by
    let U : Matrix (Fin d) (Fin d) ℂ := hρ.1.1.eigenvectorUnitary.1
    let ev := hρ.1.1.eigenvalues
    have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hρ.1.1
    have hev_nn : ∀ k : Fin d, 0 ≤ ev k := hρ.1.eigenvalues_nonneg
    have hsum_ev : ∑ k : Fin d, ev k = 1 := by
      have htr := congrArg Complex.re hρ.2
      conv_lhs at htr => rw [← spectral_decomp hρ.1.1]
      rw [Matrix.trace_mul_cycle U _ Uᴴ, hUhU, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum, Complex.one_re] at htr
      simpa using htr
    have hev_le1 : ∀ k : Fin d, ev k ≤ 1 := fun k => by
      rw [← hsum_ev]
      exact Finset.single_le_sum (fun m _ => hev_nn m) (Finset.mem_univ k)
    have htr2 : hsNormSq ρ = ∑ k : Fin d, (ev k) ^ 2 := by
      unfold hsNormSq
      rw [hρ.1.1.eq]
      have hsq_cfc : ρ * ρ = matCFC hρ.1.1 (fun t => t ^ 2) := by
        conv_lhs => rw [← matCFC_id hρ.1.1]
        rw [matCFC_mul]
        congr 1; ext t; ring
      rw [hsq_cfc, matCFC_trace, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
    rw [htr2, ← hsum_ev]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [hev_nn k, hev_le1 k]
  have hentry_sq : Complex.normSq (ρ i j) ≤ hsNormSq ρ := by
    rw [hsNormSq_eq_sum_normSq]
    refine le_trans
      (Finset.single_le_sum (fun c _ => Complex.normSq_nonneg (ρ i c)) (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum
      (fun r _ => Finset.sum_nonneg fun c _ => Complex.normSq_nonneg (ρ r c)) (Finset.mem_univ i)
  have hsq1 : ‖ρ i j‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact le_trans hentry_sq hhs_le
  nlinarith [norm_nonneg (ρ i j)]

/-- **Quantum Channel Fixed-Point Theorem**:
    Every finite-dimensional channel `W : CPTPMap d d` (`0 < d`) admits at least one density
    matrix `π` (`IsDensityMatrix π`) satisfying `W.apply π = π`. -/
theorem exists_cptp_fixed_density_matrix {d : ℕ} (hd : 0 < d) (W : CPTPMap d d) :
    ∃ π : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix π ∧ W.apply π = π := by
  let ρ₀ : Matrix (Fin d) (Fin d) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hρ₀ : IsDensityMatrix ρ₀ := isDensityMatrix_maximally_mixed hd
  let iterW : ℕ → Matrix (Fin d) (Fin d) ℂ := fun t => Nat.rec ρ₀ (fun _ M => W.apply M) t
  have hiter_dens : ∀ t : ℕ, IsDensityMatrix (iterW t) := by
    intro t
    induction t with
    | zero => exact hρ₀
    | succ t ih => exact W.map_density ih
  let cesaro : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k =>
    ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ t ∈ Finset.range (k + 1), iterW t
  have hcesaro_dens : ∀ k : ℕ, IsDensityMatrix (cesaro k) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · exact (isPSD_sum _ _ fun t _ => (hiter_dens t).1).smul_real
        (inv_nonneg.mpr (le_of_lt hk_pos))
    · dsimp only [cesaro]
      rw [Matrix.trace_smul, trace_sum, Finset.sum_congr rfl (fun t _ => (hiter_dens t).2),
          Finset.sum_const, Finset.card_range]
      have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hnsmul : (k + 1) • (1 : ℂ) = ((k + 1 : ℕ) : ℂ) := by simp
      rw [hnsmul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
          inv_mul_cancel₀ hk_ne]
  let seqTuple : ℕ → (Fin d × Fin d → ℂ) := fun k p => cesaro k p.1 p.2
  let Kset : Set (Fin d × Fin d → ℂ) :=
    Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hK_compact : IsCompact Kset :=
    isCompact_univ_pi (fun _ => ProperSpace.isCompact_closedBall (0 : ℂ) 1)
  have hseq_mem : ∀ k : ℕ, seqTuple k ∈ Kset := by
    intro k p _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_entry_le_one_of_isDensityMatrix (hcesaro_dens k) p.1 p.2
  rcases hK_compact.tendsto_subseq hseq_mem with ⟨g, _, φ, hφ_mono, hφ_lim⟩
  let π : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => g (i, j)
  have hentry_lim : ∀ i j : Fin d,
      Tendsto (fun k : ℕ => cesaro (φ k) i j) atTop (𝓝 (π i j)) := by
    intro i j
    exact (tendsto_pi_nhds.mp hφ_lim) (i, j)
  have hW_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin d) (Fin d) ℂ),
      W.apply (∑ t ∈ s, f t) = ∑ t ∈ s, W.apply (f t) :=
    fun s f => map_sum W.toLinearMap f s
  have hW_lim : ∀ i j : Fin d,
      Tendsto (fun k : ℕ => (W.apply (cesaro (φ k))) i j) atTop (𝓝 ((W.apply π) i j)) := by
    intro i j
    simp only [CPTPMap.apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    refine tendsto_sum_finset_complex _ _ _ fun α _ => ?_
    refine tendsto_sum_finset_complex _ _ _ fun x _ => ?_
    refine (tendsto_sum_finset_complex _ _ _ fun y _ => ?_).mul tendsto_const_nhds
    exact tendsto_const_nhds.mul (hentry_lim y x)
  have hπ_herm : π.IsHermitian := by
    ext i j
    have h1 : Tendsto (fun k : ℕ => (cesaro (φ k))ᴴ i j) atTop (𝓝 (πᴴ i j)) := by
      simp only [conjTranspose_apply]
      exact (continuous_star.tendsto (π j i)).comp (hentry_lim j i)
    have h2 : Tendsto (fun k : ℕ => (cesaro (φ k))ᴴ i j) atTop (𝓝 (π i j)) := by
      have heq : (fun k : ℕ => (cesaro (φ k))ᴴ i j) = (fun k : ℕ => cesaro (φ k) i j) :=
        funext fun k => by rw [(hcesaro_dens (φ k)).1.1.eq]
      rw [heq]
      exact hentry_lim i j
    exact tendsto_nhds_unique h1 h2
  have hπ_psd : IsPSD π := by
    refine ⟨hπ_herm, fun v => ?_⟩
    have hq_lim : Tendsto (fun k : ℕ => (vecQuad (cesaro (φ k)) v).re)
        atTop (𝓝 (vecQuad π v).re) := by
      have hq_c : Tendsto (fun k : ℕ => vecQuad (cesaro (φ k)) v) atTop (𝓝 (vecQuad π v)) := by
        simp only [vecQuad, mulVec, dotProduct]
        refine tendsto_sum_finset_complex _ _ _ fun i _ => ?_
        refine tendsto_const_nhds.mul (tendsto_sum_finset_complex _ _ _ fun j _ => ?_)
        exact (hentry_lim i j).mul tendsto_const_nhds
      exact Complex.continuous_re.continuousAt.tendsto.comp hq_c
    exact ge_of_tendsto hq_lim (Eventually.of_forall fun k => (hcesaro_dens (φ k)).1.2 v)
  have hπ_tr : Matrix.trace π = 1 := by
    have htr_lim : Tendsto (fun k : ℕ => Matrix.trace (cesaro (φ k))) atTop (𝓝 (Matrix.trace π)) := by
      simp only [Matrix.trace, Matrix.diag]
      exact tendsto_sum_finset_complex _ _ _ fun i _ => hentry_lim i i
    have htr_const : Tendsto (fun k : ℕ => Matrix.trace (cesaro (φ k))) atTop (𝓝 (1 : ℂ)) := by
      have heq : (fun k : ℕ => Matrix.trace (cesaro (φ k))) = fun _ => (1 : ℂ) :=
        funext fun k => (hcesaro_dens (φ k)).2
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htr_lim htr_const
  have htele : ∀ m : ℕ,
      W.apply (cesaro m) - cesaro m =
        ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (iterW (m + 1) - iterW 0) := by
    intro m
    let c_m : ℂ := ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    change W.apply (c_m • ∑ t ∈ Finset.range (m + 1), iterW t) -
        c_m • ∑ t ∈ Finset.range (m + 1), iterW t =
      c_m • (iterW (m + 1) - iterW 0)
    have hsmul : W.apply (c_m • ∑ t ∈ Finset.range (m + 1), iterW t) =
        c_m • W.apply (∑ t ∈ Finset.range (m + 1), iterW t) :=
      W.apply_smul c_m _
    rw [hsmul, hW_sum, ← smul_sub]
    congr 1
    have hsucc : ∀ t : ℕ, W.apply (iterW t) = iterW (t + 1) := fun _ => rfl
    simp_rw [hsucc, ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub iterW (m + 1)
  have hdiff_zero : ∀ i j : Fin d, (W.apply π - π) i j = 0 := by
    intro i j
    have hlim1 : Tendsto (fun k : ℕ => (W.apply (cesaro (φ k)) - cesaro (φ k)) i j)
        atTop (𝓝 ((W.apply π - π) i j)) := by
      simp only [Matrix.sub_apply]
      exact (hW_lim i j).sub (hentry_lim i j)
    have hlim0 : Tendsto (fun k : ℕ => (W.apply (cesaro (φ k)) - cesaro (φ k)) i j)
        atTop (𝓝 (0 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h2_lim : Tendsto (fun k : ℕ => (2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← mul_zero (2 : ℝ)]
        exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rcases (Metric.tendsto_atTop.mp h2_lim ε hε) with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_zero_right, htele (φ k)]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hφ_pos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by positivity
      have hk_le_φ : (k : ℝ) + 1 ≤ ((φ k + 1 : ℕ) : ℝ) := by
        have h1 : k ≤ φ k := hφ_mono.id_le k
        exact_mod_cast Nat.add_le_add_right h1 1
      have hinv_le : |(((φ k + 1 : ℕ) : ℝ))⁻¹| ≤ 1 / ((k : ℝ) + 1) := by
        rw [abs_of_pos (inv_pos.mpr hφ_pos), ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hk_le_φ
      have hnorm_sub : ‖iterW (φ k + 1) i j - iterW 0 i j‖ ≤ 2 := by
        calc
          ‖iterW (φ k + 1) i j - iterW 0 i j‖
              ≤ ‖iterW (φ k + 1) i j‖ + ‖iterW 0 i j‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add
              (norm_entry_le_one_of_isDensityMatrix (hiter_dens (φ k + 1)) i j)
              (norm_entry_le_one_of_isDensityMatrix (hiter_dens 0) i j)
          _ = 2 := by norm_num
      have hNk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hNk
      have hprod_le : |(((φ k + 1 : ℕ) : ℝ))⁻¹| * ‖iterW (φ k + 1) i j - iterW 0 i j‖ ≤
          2 * (1 / ((k : ℝ) + 1)) := by
        calc
          |(((φ k + 1 : ℕ) : ℝ))⁻¹| * ‖iterW (φ k + 1) i j - iterW 0 i j‖
              ≤ (1 / ((k : ℝ) + 1)) * 2 :=
                mul_le_mul hinv_le hnorm_sub (norm_nonneg _) (by positivity)
          _ = 2 * (1 / ((k : ℝ) + 1)) := mul_comm _ _
      exact lt_of_le_of_lt hprod_le hNk
    exact tendsto_nhds_unique hlim1 hlim0
  have hfix : W.apply π = π := by
    ext i j
    exact sub_eq_zero.mp (hdiff_zero i j)
  exact ⟨π, ⟨hπ_psd, hπ_tr⟩, hfix⟩

/-! ## 3. Perturbed Stochastic Matrix Right-Inverse Lemma (Finite-Dimensional `ℓ_∞`) -/

/-- Any `s × s` real row-stochastic matrix `P` (`s ≥ 1`, `∀ a, ∑ b, P a b = 1`) within `ℓ_∞`
    row-sum distance `θ < 1` of the identity (`∀ a, ∑ b, |(1 - P) a b| ≤ θ`) admits a right
    inverse `Q` (`P * Q = 1`) whose rows also sum to `1` (`∀ b, ∑ d, Q b d = 1`) and whose
    entries satisfy `|Q b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d| ≤ θ / (1 - θ)`. -/
lemma exists_stochastic_right_inverse_of_diag_dominant {s : ℕ} (hs : 0 < s)
    (P : Matrix (Fin s) (Fin s) ℝ)
    (hrow : ∀ a : Fin s, ∑ b : Fin s, P a b = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdom : ∀ a : Fin s, ∑ b : Fin s, |(1 - P) a b| ≤ θ) :
    ∃ Q : Matrix (Fin s) (Fin s) ℝ,
      P * Q = 1 ∧
      (∀ b : Fin s, ∑ d : Fin s, Q b d = 1) ∧
      (∀ b d : Fin s, |Q b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d| ≤ θ / (1 - θ)) := by
  let D : Matrix (Fin s) (Fin s) ℝ := 1 - P
  have hP_eq : ∀ v : Fin s → ℝ, P *ᵥ v = v - D *ᵥ v := by
    intro v
    dsimp [D]
    rw [sub_mulVec, one_mulVec, sub_sub_cancel]
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hcoercive : ∀ (v : Fin s → ℝ) {B : ℝ},
      0 ≤ B → (∀ a : Fin s, |(P *ᵥ v) a| ≤ B) →
      ∀ b : Fin s, |v b| ≤ B / (1 - θ) := by
    intro v B hB hPv b
    have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ (fun a : Fin s => |v a|) huniv_ne with
      ⟨a₀, _, ha₀_max⟩
    have hDv_le : |(D *ᵥ v) a₀| ≤ θ * |v a₀| := by
      calc
        |(D *ᵥ v) a₀| = |∑ c : Fin s, D a₀ c * v c| := rfl
        _ ≤ ∑ c : Fin s, |D a₀ c * v c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin s, |D a₀ c| * |v c| :=
            Finset.sum_congr rfl fun c _ => abs_mul _ _
        _ ≤ ∑ c : Fin s, |D a₀ c| * |v a₀| :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (ha₀_max c (Finset.mem_univ c)) (abs_nonneg _)
        _ = (∑ c : Fin s, |D a₀ c|) * |v a₀| := (Finset.sum_mul _ _ _).symm
        _ ≤ θ * |v a₀| := mul_le_mul_of_nonneg_right (hdom a₀) (abs_nonneg _)
    have hPv_a₀ : (1 - θ) * |v a₀| ≤ |(P *ᵥ v) a₀| := by
      have h1 : |v a₀| - |(D *ᵥ v) a₀| ≤ |v a₀ - (D *ᵥ v) a₀| := abs_sub_abs_le_abs_sub _ _
      have h2 : (P *ᵥ v) a₀ = v a₀ - (D *ᵥ v) a₀ := congrFun (hP_eq v) a₀
      rw [← h2] at h1
      nlinarith
    have hva₀_le : |v a₀| ≤ B / (1 - θ) := by
      rw [le_div_iff₀ h1θ_pos, mul_comm]
      exact le_trans hPv_a₀ (hPv a₀)
    exact le_trans (ha₀_max b (Finset.mem_univ b)) hva₀_le
  have hinj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    ext b
    have h0 := hcoercive v (le_refl 0) (fun a => by rw [hv]; simp) b
    rw [zero_div] at h0
    exact abs_nonpos_iff.mp h0
  have hsurj : Function.Surjective P.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e_vec : Fin s → (Fin s → ℝ) := fun d => Pi.single d (1 : ℝ)
  choose q hq using fun d : Fin s => hsurj (e_vec d)
  let Q : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun b d => q d b
  have hPQ : P * Q = 1 := by
    ext c d
    have hcd := congrFun (hq d) c
    simpa [Q, e_vec, Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hcd
  have hQ_row : ∀ b : Fin s, ∑ d : Fin s, Q b d = 1 := by
    let u : Fin s → ℝ := fun b => ∑ d : Fin s, Q b d
    let ones : Fin s → ℝ := fun _ => 1
    have hPu : P.mulVecLin u = P.mulVecLin ones := by
      ext c
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, u, ones, mul_one, hrow c]
      calc
        (∑ b : Fin s, P c b * ∑ d : Fin s, Q b d)
            = ∑ d : Fin s, ∑ b : Fin s, P c b * Q b d := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ = ∑ d : Fin s, (P * Q) c d := rfl
        _ = ∑ d : Fin s, (1 : Matrix (Fin s) (Fin s) ℝ) c d := by rw [hPQ]
        _ = 1 := by
              rw [Finset.sum_eq_single c]
              · simp
              · intro d _ hne; exact Matrix.one_apply_ne (Ne.symm hne)
              · intro hnot; exact False.elim (hnot (Finset.mem_univ c))
    have hu_eq := hinj hPu
    intro b
    exact congrFun hu_eq b
  have hQ_err : ∀ b d : Fin s, |Q b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d| ≤ θ / (1 - θ) := by
    intro b d
    let w : Fin s → ℝ := fun x => q d x - e_vec d x
    have hPw : P *ᵥ w = fun a => D a d := by
      have h1 : P *ᵥ w = P *ᵥ q d - P *ᵥ e_vec d := mulVec_sub P (q d) (e_vec d)
      have hqd : P *ᵥ q d = e_vec d := hq d
      rw [h1, hqd, hP_eq (e_vec d)]
      ext a
      simp only [e_vec, Pi.sub_apply, sub_sub_cancel, mulVec, dotProduct]
      rw [Finset.sum_eq_single d]
      · simp
      · intro c _ hcd; simp [Pi.single_eq_of_ne hcd]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ d))
    have hPw_le : ∀ a : Fin s, |(P *ᵥ w) a| ≤ θ := by
      intro a
      rw [hPw]
      exact le_trans
        (Finset.single_le_sum (fun c _ => abs_nonneg (D a c)) (Finset.mem_univ d))
        (hdom a)
    have hwb := hcoercive w hθ0 hPw_le b
    have hw_eq : w b = Q b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d := by
      dsimp only [w, Q, e_vec]
      simp [Matrix.one_apply, Pi.single_apply]
    rwa [← hw_eq]
  exact ⟨Q, hPQ, hQ_row, hQ_err⟩

/-! ## 4. Finite-Sample Chebyshev–Block Frequency Test & Faithful State Preparation -/

/-- Elementary Chebyshev bound on product distributions `(Fin k → Fin d) → ℝ`:
    if `q : Fin d → ℝ` is a probability distribution (`q y ≥ 0`, `∑ y, q y = 1`) and
    `g : Fin d → ℝ` takes values in `[0, 1]` with expectation `p = ∑ y, g y * q y`, then
    `∑ x : Fin k → Fin d, (∏ t, q (x t)) * (∑ t, (g (x t) - p))^2 ≤ k`. -/
lemma product_dist_variance_le_card {d k : ℕ}
    (q : Fin d → ℝ) (hq_nn : ∀ y : Fin d, 0 ≤ q y) (hq_sum : ∑ y : Fin d, q y = 1)
    (g : Fin d → ℝ) (hg0 : ∀ y : Fin d, 0 ≤ g y) (hg1 : ∀ y : Fin d, g y ≤ 1) :
    let p : ℝ := ∑ y : Fin d, g y * q y
    (∑ x : Fin k → Fin d,
      (∏ t : Fin k, q (x t)) * ((∑ t : Fin k, (g (x t) - p)) ^ 2)) ≤ (k : ℝ) := by
  intro p
  let h : Fin d → ℝ := fun y => g y - p
  have hh_mean : ∑ y : Fin d, q y * h y = 0 := by
    dsimp [h]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    have hcomm : (∑ y : Fin d, q y * g y) = p :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hcomm, sub_self]
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun y _ => mul_nonneg (hg0 y) (hq_nn y)
  have hp1 : p ≤ 1 := by
    calc
      p = ∑ y : Fin d, g y * q y := rfl
      _ ≤ ∑ y : Fin d, 1 * q y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hg1 y) (hq_nn y)
      _ = 1 := by simp [hq_sum]
  have hh_sq_le : ∀ y : Fin d, (h y) ^ 2 ≤ 1 := by
    intro y
    have habs : |h y| ≤ 1 := by
      dsimp [h]
      rw [abs_le]
      have hgy0 := hg0 y
      have hgy1 := hg1 y
      constructor <;> linarith
    nlinarith [abs_nonneg (h y), sq_abs (h y)]
  have h1_var : ∑ y : Fin d, q y * (h y) ^ 2 ≤ 1 := by
    calc
      ∑ y : Fin d, q y * (h y) ^ 2 ≤ ∑ y : Fin d, q y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh_sq_le y) (hq_nn y)
      _ = 1 := by simp [hq_sum]
  have hexp_sq : ∀ x : Fin k → Fin d,
      (∑ t : Fin k, h (x t)) ^ 2 =
        ∑ t₁ : Fin k, ∑ t₂ : Fin k, h (x t₁) * h (x t₂) := by
    intro x
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₁ _ => Finset.mul_sum _ _ _
  change (∑ x : Fin k → Fin d, (∏ t : Fin k, q (x t)) * (∑ t : Fin k, h (x t)) ^ 2) ≤ (k : ℝ)
  simp_rw [hexp_sq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ t₁ : Fin k, ∑ x : Fin k → Fin d, ∑ t₂ : Fin k,
      (∏ t : Fin k, q (x t)) * (h (x t₁) * h (x t₂))) =
      ∑ t₁ : Fin k, ∑ t₂ : Fin k, ∑ x : Fin k → Fin d,
        (∏ t : Fin k, q (x t)) * (h (x t₁) * h (x t₂)) :=
    Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
  rw [hswap]
  have hpair_le : ∀ t₁ t₂ : Fin k,
      (∑ x : Fin k → Fin d, (∏ t : Fin k, q (x t)) * (h (x t₁) * h (x t₂))) ≤
        if t₁ = t₂ then 1 else 0 := by
    intro t₁ t₂
    by_cases heq : t₁ = t₂
    · subst heq
      simp only [↓reduceIte]
      let esplit := Equiv.piSplitAt t₁ (fun _ : Fin k => Fin d)
      rw [← esplit.symm.sum_comp, Fintype.sum_prod_type]
      have hsplit_term : ∀ (y : Fin d) (rest : { t : Fin k // t ≠ t₁ } → Fin d),
          (∏ t : Fin k, q (esplit.symm (y, rest) t)) *
            (h (esplit.symm (y, rest) t₁) * h (esplit.symm (y, rest) t₁)) =
          (q y * (h y) ^ 2) * (∏ t : { t : Fin k // t ≠ t₁ }, q (rest t)) := by
        intro y rest
        have hprod : (∏ t : Fin k, q (esplit.symm (y, rest) t)) =
            q y * ∏ t : { t : Fin k // t ≠ t₁ }, q (rest t) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁)]
          have hy : esplit.symm (y, rest) t₁ = y := by
            change (esplit (esplit.symm (y, rest))).1 = y
            rw [Equiv.apply_symm_apply]
          rw [hy]
          congr 1
          let erest : { t : Fin k // t ∈ Finset.univ.erase t₁ } ≃ { t : Fin k // t ≠ t₁ } :=
            { toFun := fun ⟨t, ht⟩ => ⟨t, (Finset.mem_erase.mp ht).1⟩
              invFun := fun ⟨t, ht⟩ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [← Finset.prod_coe_sort (Finset.univ.erase t₁), ← erest.symm.prod_comp]
          refine Fintype.prod_congr _ _ fun ⟨t, hne⟩ => ?_
          change q ((esplit (esplit.symm (y, rest))).2 ⟨t, hne⟩) = q (rest ⟨t, hne⟩)
          rw [Equiv.apply_symm_apply]
        have hy : esplit.symm (y, rest) t₁ = y := by
          change (esplit (esplit.symm (y, rest))).1 = y
          rw [Equiv.apply_symm_apply]
        rw [hprod, hy, sq]
        ring
      simp_rw [hsplit_term, ← Finset.mul_sum]
      have hrest_sum : (∑ rest : { t : Fin k // t ≠ t₁ } → Fin d,
          ∏ t : { t : Fin k // t ≠ t₁ }, q (rest t)) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : { t : Fin k // t ≠ t₁ }) (y : Fin d) => q y)]
        simp [hq_sum]
      simp_rw [hrest_sum, mul_one]
      exact h1_var
    · simp only [heq, ↓reduceIte]
      let esplit := Equiv.piSplitAt t₁ (fun _ : Fin k => Fin d)
      rw [← esplit.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hzero_eq : ∀ rest : { t : Fin k // t ≠ t₁ } → Fin d,
          (∑ y : Fin d,
            (∏ t : Fin k, q (esplit.symm (y, rest) t)) *
              (h (esplit.symm (y, rest) t₁) * h (esplit.symm (y, rest) t₂))) = 0 := by
        intro rest
        have hterm : ∀ y : Fin d,
            (∏ t : Fin k, q (esplit.symm (y, rest) t)) *
              (h (esplit.symm (y, rest) t₁) * h (esplit.symm (y, rest) t₂)) =
            (q y * h y) *
              ((∏ t : { t : Fin k // t ≠ t₁ }, q (rest t)) * h (rest ⟨t₂, Ne.symm heq⟩)) := by
          intro y
          have hprod : (∏ t : Fin k, q (esplit.symm (y, rest) t)) =
              q y * ∏ t : { t : Fin k // t ≠ t₁ }, q (rest t) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁)]
            have hy : esplit.symm (y, rest) t₁ = y := by
              change (esplit (esplit.symm (y, rest))).1 = y
              rw [Equiv.apply_symm_apply]
            rw [hy]
            congr 1
            let erest : { t : Fin k // t ∈ Finset.univ.erase t₁ } ≃ { t : Fin k // t ≠ t₁ } :=
              { toFun := fun ⟨t, ht⟩ => ⟨t, (Finset.mem_erase.mp ht).1⟩
                invFun := fun ⟨t, ht⟩ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            rw [← Finset.prod_coe_sort (Finset.univ.erase t₁), ← erest.symm.prod_comp]
            refine Fintype.prod_congr _ _ fun ⟨t, hne⟩ => ?_
            change q ((esplit (esplit.symm (y, rest))).2 ⟨t, hne⟩) = q (rest ⟨t, hne⟩)
            rw [Equiv.apply_symm_apply]
          have hy1 : esplit.symm (y, rest) t₁ = y := by
            change (esplit (esplit.symm (y, rest))).1 = y
            rw [Equiv.apply_symm_apply]
          have hy2 : esplit.symm (y, rest) t₂ = rest ⟨t₂, Ne.symm heq⟩ := by
            change (esplit (esplit.symm (y, rest))).2 ⟨t₂, Ne.symm heq⟩ = rest ⟨t₂, Ne.symm heq⟩
            rw [Equiv.apply_symm_apply]
          rw [hprod, hy1, hy2]
          ring
        simp_rw [hterm, ← Finset.sum_mul, hh_mean, zero_mul]
      rw [Finset.sum_eq_zero fun rest _ => hzero_eq rest]
  calc
    (∑ t₁ : Fin k, ∑ t₂ : Fin k, ∑ x : Fin k → Fin d,
        (∏ t : Fin k, q (x t)) * (h (x t₁) * h (x t₂)))
        ≤ ∑ t₁ : Fin k, ∑ t₂ : Fin k, (if t₁ = t₂ then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => hpair_le t₁ t₂
    _ = (k : ℝ) := by simp

/-- Iterated Kronecker tensor product of an `m`-tuple of `D × D` matrices. -/
def prodMat {D : ℕ} : (m : ℕ) → (Fin m → Matrix (Fin D) (Fin D) ℂ) →
    Matrix (Fin (D ^ m)) (Fin (D ^ m)) ℂ
  | 0, _ => 1
  | m + 1, F => prodMat m (fun i => F i.castSucc) ⊗ₘ F (Fin.last m)

lemma prodMat_mul {D : ℕ} : ∀ (m : ℕ) (F G : Fin m → Matrix (Fin D) (Fin D) ℂ),
    prodMat m F * prodMat m G = prodMat m (fun i => F i * G i)
  | 0, _, _ => Matrix.mul_one (1 : Matrix (Fin (D ^ 0)) (Fin (D ^ 0)) ℂ)
  | m + 1, F, G => by
    change (prodMat m (fun i => F i.castSucc) ⊗ₘ F (Fin.last m)) *
        (prodMat m (fun i => G i.castSucc) ⊗ₘ G (Fin.last m)) =
      prodMat m (fun i => F i.castSucc * G i.castSucc) ⊗ₘ (F (Fin.last m) * G (Fin.last m))
    rw [matTensor_mul, prodMat_mul m]

lemma prodMat_conj {D : ℕ} : ∀ (m : ℕ) (F : Fin m → Matrix (Fin D) (Fin D) ℂ),
    (prodMat m F)ᴴ = prodMat m (fun i => (F i)ᴴ)
  | 0, _ => Matrix.conjTranspose_one
  | m + 1, F => by
    change (prodMat m (fun i => F i.castSucc) ⊗ₘ F (Fin.last m))ᴴ =
      prodMat m (fun i => (F i.castSucc)ᴴ) ⊗ₘ (F (Fin.last m))ᴴ
    rw [matTensor_conjTranspose, prodMat_conj m]

lemma prodMat_one {D : ℕ} : ∀ m : ℕ, prodMat m (fun _ : Fin m => (1 : Matrix (Fin D) (Fin D) ℂ)) = 1
  | 0 => rfl
  | m + 1 => by
    have h1 : prodMat (m + 1) (fun _ : Fin (m + 1) => (1 : Matrix (Fin D) (Fin D) ℂ)) =
        prodMat m (fun _ : Fin m => (1 : Matrix (Fin D) (Fin D) ℂ)) ⊗ₘ
          (1 : Matrix (Fin D) (Fin D) ℂ) := rfl
    exact h1.trans ((congrArg₂ (· ⊗ₘ ·) (prodMat_one m) rfl).trans (matTensor_one (D ^ m) D))

lemma prodMat_const {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    ∀ m : ℕ, prodMat m (fun _ : Fin m => B) = matTensorPow B m
  | 0 => rfl
  | m + 1 => by
    change prodMat m (fun _ => B) ⊗ₘ B = matTensorPow B m ⊗ₘ B
    rw [prodMat_const B m]

lemma prodMat_apply_tuple {D : ℕ} :
    ∀ (m : ℕ) (F : Fin m → Matrix (Fin D) (Fin D) ℂ) (X_tup Y_tup : Fin m → Fin D),
      prodMat m F ((tupleEquivPow D m).symm X_tup) ((tupleEquivPow D m).symm Y_tup) =
        ∏ i : Fin m, F i (X_tup i) (Y_tup i)
  | 0, F, X_tup, Y_tup => by
    have hXY : X_tup = Y_tup := funext fun i => Fin.elim0 i
    subst hXY
    unfold prodMat
    rw [Matrix.one_apply_eq]
    simp
  | m + 1, F, X_tup, Y_tup => by
    let px : (Fin m → Fin D) × Fin D :=
      Equiv.prodComm _ _ ((Fin.snocEquiv (fun _ : Fin (m + 1) => Fin D)).symm X_tup)
    let py : (Fin m → Fin D) × Fin D :=
      Equiv.prodComm _ _ ((Fin.snocEquiv (fun _ : Fin (m + 1) => Fin D)).symm Y_tup)
    have hx_symm : (tupleEquivPow D (m + 1)).symm X_tup =
        finProdFinEquiv ((tupleEquivPow D m).symm px.1, px.2) := rfl
    have hy_symm : (tupleEquivPow D (m + 1)).symm Y_tup =
        finProdFinEquiv ((tupleEquivPow D m).symm py.1, py.2) := rfl
    unfold prodMat
    rw [hx_symm, hy_symm, matTensor_apply]
    simp only [Equiv.symm_apply_apply]
    rw [prodMat_apply_tuple m (fun i => F i.castSucc) px.1 py.1]
    have hx_snoc : Fin.snoc px.1 px.2 = X_tup :=
      (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin D)).apply_symm_apply X_tup
    have hy_snoc : Fin.snoc py.1 py.2 = Y_tup :=
      (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin D)).apply_symm_apply Y_tup
    conv_rhs => rw [← hx_snoc, ← hy_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma matTensorPow_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) :
    ∀ t : ℕ, (matTensorPow U t)ᴴ * matTensorPow U t = 1 ∧
      matTensorPow U t * (matTensorPow U t)ᴴ = 1
  | 0 => by
    unfold matTensorPow
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
    exact ⟨rfl, rfl⟩
  | t + 1 => by
    change (matTensorPow U t ⊗ₘ U)ᴴ * (matTensorPow U t ⊗ₘ U) = 1 ∧
      (matTensorPow U t ⊗ₘ U) * (matTensorPow U t ⊗ₘ U)ᴴ = 1
    rw [matTensor_conjTranspose, matTensor_mul, matTensor_mul,
        (matTensorPow_unitary h1 h2 t).1, (matTensorPow_unitary h1 h2 t).2,
        h1, h2, matTensor_one]
    exact ⟨rfl, rfl⟩

lemma matTensorPow_conj_mul {d : ℕ} (U A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ t : ℕ, (matTensorPow U t)ᴴ * matTensorPow A t * matTensorPow U t =
      matTensorPow (Uᴴ * A * U) t
  | 0 => by
    unfold matTensorPow
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  | t + 1 => by
    change (matTensorPow U t ⊗ₘ U)ᴴ * (matTensorPow A t ⊗ₘ A) * (matTensorPow U t ⊗ₘ U) =
      matTensorPow (Uᴴ * A * U) t ⊗ₘ (Uᴴ * A * U)
    rw [matTensor_conjTranspose, matTensor_mul, matTensor_mul, matTensorPow_conj_mul U A t]

/-- Any two distinct density matrices `ρ_a ≠ ρ_b` on `ℂ^{d₁}` are separated in expectation by an
    eigenbasis unitary `U` and a `{0, 1}`-valued measurement indicator `g : Fin d₁ → ℝ`. -/
lemma exists_sep_unitary_and_indicator {d₁ : ℕ}
    (ρ₁ ρ₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) (hne : ρ₁ ≠ ρ₂) :
    ∃ (U : Matrix (Fin d₁) (Fin d₁) ℂ) (g : Fin d₁ → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ y : Fin d₁, g y = 0 ∨ g y = 1) ∧
      (∑ y : Fin d₁, g y * ((Uᴴ * ρ₂ * U) y y).re) <
        (∑ y : Fin d₁, g y * ((Uᴴ * ρ₁ * U) y y).re) := by
  have hdiff_ne : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_H : (ρ₁ - ρ₂).IsHermitian := hρ₁.1.1.sub hρ₂.1.1
  let U : Matrix (Fin d₁) (Fin d₁) ℂ := hdiff_H.eigenvectorUnitary.1
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hdiff_H
  have hUUh : U * Uᴴ = 1 := eigenvectorUnitary_mul_conj hdiff_H
  have hex_pos : ∃ y₀ : Fin d₁, 0 < hdiff_H.eigenvalues y₀ := by
    by_contra hno_pos
    have hall_np : ∀ y : Fin d₁, hdiff_H.eigenvalues y ≤ 0 :=
      fun y => le_of_not_gt fun hy => hno_pos ⟨y, hy⟩
    have hsum0 : ∑ y : Fin d₁, hdiff_H.eigenvalues y = 0 := by
      have htr : Matrix.trace (ρ₁ - ρ₂) = 0 := by
        rw [trace_sub, hρ₁.2, hρ₂.2, sub_self]
      conv_lhs at htr => rw [← matCFC_id hdiff_H]
      rw [matCFC_trace] at htr
      have hre := congrArg Complex.re htr
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
      exact hre
    have hall0 : ∀ y : Fin d₁, hdiff_H.eigenvalues y = 0 := by
      intro y
      have hneg_sum : ∑ z : Fin d₁, (-hdiff_H.eigenvalues z) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => neg_nonneg.mpr (hall_np z))).mp hneg_sum y (Finset.mem_univ y)
      linarith
    apply hdiff_ne
    rw [← spectral_decomp hdiff_H]
    have hd0 : Matrix.diagonal (fun y => ((hdiff_H.eigenvalues y : ℝ) : ℂ)) = 0 := by
      ext y₁ y₂
      by_cases hy : y₁ = y₂
      · subst hy; simp [hall0 y₁]
      · simp [diagonal_apply_ne _ hy]
    change (U * Matrix.diagonal (fun y => ((hdiff_H.eigenvalues y : ℝ) : ℂ)) * Uᴴ) = 0
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  rcases hex_pos with ⟨y₀, hy₀_pos⟩
  let g : Fin d₁ → ℝ := fun y => if y = y₀ then 1 else 0
  have hg01 : ∀ y : Fin d₁, g y = 0 ∨ g y = 1 := by
    intro y; dsimp [g]; by_cases hy : y = y₀ <;> simp [hy]
  refine ⟨U, g, hUhU, hUUh, hg01, ?_⟩
  have hsum_single : ∀ M : Matrix (Fin d₁) (Fin d₁) ℂ,
      (∑ y : Fin d₁, g y * ((Uᴴ * M * U) y y).re) = ((Uᴴ * M * U) y₀ y₀).re := by
    intro M
    rw [Finset.sum_eq_single y₀]
    · simp [g]
    · intro y _ hne_y; simp [g, hne_y]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ y₀))
  rw [hsum_single ρ₂, hsum_single ρ₁]
  let D_ev := Matrix.diagonal (fun y => ((hdiff_H.eigenvalues y : ℝ) : ℂ))
  have hdiag_diff : (Uᴴ * (ρ₁ - ρ₂) * U) y₀ y₀ = (hdiff_H.eigenvalues y₀ : ℂ) := by
    have hsp : Uᴴ * (ρ₁ - ρ₂) * U = D_ev := by
      have hsd : ρ₁ - ρ₂ = U * D_ev * Uᴴ := (spectral_decomp hdiff_H).symm
      rw [hsd]
      calc
        Uᴴ * (U * D_ev * Uᴴ) * U
            = (Uᴴ * U) * D_ev * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D_ev := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    rw [hsp]
    exact diagonal_apply_eq _ y₀
  have hre_diff : ((Uᴴ * ρ₁ * U) y₀ y₀).re - ((Uᴴ * ρ₂ * U) y₀ y₀).re =
      hdiff_H.eigenvalues y₀ := by
    have h1 : Uᴴ * (ρ₁ - ρ₂) * U = Uᴴ * ρ₁ * U - Uᴴ * ρ₂ * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have h2 := congrArg Complex.re hdiag_diff
    rw [h1, Matrix.sub_apply, Complex.sub_re, Complex.ofReal_re] at h2
    exact h2
  linarith

/-- Quadratic form eigenvalue bounds `μ ‖v‖² ≤ Re⟨v, σ v⟩ ≤ ‖v‖²` for a faithful density matrix. -/
lemma exists_faithful_state_quad_bounds {d_π : ℕ} (hd_π : 0 < d_π)
    {σ : Matrix (Fin d_π) (Fin d_π) ℂ} (hσ : IsFaithfulState σ) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ v : Fin d_π → ℂ,
        μ * (∑ a : Fin d_π, Complex.normSq (v a)) ≤ (vecQuad σ v).re ∧
        (vecQuad σ v).re ≤ ∑ a : Fin d_π, Complex.normSq (v a) := by
  let Hc := hσ.1.isPSD.1
  let Vc : Matrix (Fin d_π) (Fin d_π) ℂ := Hc.eigenvectorUnitary.1
  have hVc_Uh : Vc * Vcᴴ = 1 := eigenvectorUnitary_mul_conj Hc
  have hVc_hU : Vcᴴ * Vc = 1 := conj_mul_eigenvectorUnitary Hc
  have hev_pos : ∀ a : Fin d_π, 0 < Hc.eigenvalues a := hσ.1.eigenvalues_pos
  have hev_le1 : ∀ a : Fin d_π, Hc.eigenvalues a ≤ 1 := by
    intro a
    have hsum1 : ∑ b : Fin d_π, Hc.eigenvalues b = 1 := by
      have htr := congrArg Complex.re hσ.2
      conv_lhs at htr => rw [← spectral_decomp Hc]
      rw [Matrix.trace_mul_cycle Vc _ Vcᴴ, hVc_hU, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum, Complex.one_re] at htr
      simpa using htr
    rw [← hsum1]
    exact Finset.single_le_sum (fun b _ => le_of_lt (hev_pos b)) (Finset.mem_univ a)
  rcases Finset.exists_min_image Finset.univ Hc.eigenvalues
    ⟨⟨0, hd_π⟩, Finset.mem_univ _⟩ with ⟨a_min, _, ha_min⟩
  refine ⟨Hc.eigenvalues a_min, hev_pos a_min, fun v => ?_⟩
  let w : Fin d_π → ℂ := Vcᴴ *ᵥ v
  have hnorm_eq : (∑ a : Fin d_π, Complex.normSq (v a)) =
      ∑ a : Fin d_π, Complex.normSq (w a) := by
    have hv_eq : v = Vc *ᵥ w := by dsimp only [w]; rw [mulVec_mulVec, hVc_Uh, one_mulVec]
    rw [← vecQuad_one_re v, ← vecQuad_one_re w, hv_eq]
    have hq_eq : vecQuad (1 : Matrix (Fin d_π) (Fin d_π) ℂ) (Vc *ᵥ w) =
        vecQuad (1 : Matrix (Fin d_π) (Fin d_π) ℂ) w := by
      have h1 := vecQuad_conj (Vcᴴ) (1 : Matrix (Fin d_π) (Fin d_π) ℂ) w
      rw [conjTranspose_conjTranspose, Matrix.mul_one, hVc_hU] at h1
      exact h1.symm
    rw [hq_eq]
  have hquad_eq : (vecQuad σ v).re =
      ∑ a : Fin d_π, Hc.eigenvalues a * Complex.normSq (w a) := by
    let D_ev : Matrix (Fin d_π) (Fin d_π) ℂ :=
      Matrix.diagonal (fun a => ((Hc.eigenvalues a : ℝ) : ℂ))
    have hsd : σ = Vc * D_ev * Vcᴴ := (spectral_decomp Hc).symm
    have hq_sd : vecQuad σ v = vecQuad D_ev w := by
      conv_lhs => rw [hsd]
      exact vecQuad_conj Vc D_ev v
    rw [hq_sd]
    unfold vecQuad
    simp only [D_ev, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (starRingEnd ℂ) (w a) * ((Hc.eigenvalues a : ℂ) * w a) =
        (Hc.eigenvalues a : ℂ) * (w a * (starRingEnd ℂ) (w a)) := by ring
    rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
  rw [hnorm_eq, hquad_eq]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (ha_min a (Finset.mem_univ a)) (Complex.normSq_nonneg _)
  · calc
      ∑ a : Fin d_π, Hc.eigenvalues a * Complex.normSq (w a)
          ≤ ∑ a : Fin d_π, 1 * Complex.normSq (w a) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (hev_le1 a) (Complex.normSq_nonneg _)
      _ = ∑ a : Fin d_π, Complex.normSq (w a) := by simp

/-- Disjoint-block frequency discrimination projections:
    given `s ≥ 2` pairwise distinct density matrices `ρ : Fin s → Matrix (Fin d₁) (Fin d₁) ℂ`
    and any target error threshold `η_target > 0`, there exist a block length `k ≥ 1` and
    orthogonal projections `E_proj : Fin s → Matrix (Fin ((d₁ ^ k) ^ (s * s))) ...` summing to `1`
    whose confusion matrix `P_mat c b = Re Tr(E_proj b * ((ρ c)^{⊗ k})^{⊗ (s * s)})` is
    row-stochastic with diagonal error `1 - P_mat c c ≤ η_target` for every `c : Fin s`. -/
lemma exists_disjoint_block_freq_projections {s d₁ : ℕ} (hs_ge2 : 2 ≤ s)
    (ρ : Fin s → Matrix (Fin d₁) (Fin d₁) ℂ)
    (hρ_dens : ∀ c : Fin s, IsDensityMatrix (ρ c))
    (hρ_dist : ∀ a b : Fin s, a ≠ b → ρ a ≠ ρ b)
    {η_target : ℝ} (hη_pos : 0 < η_target) :
    ∃ (k : ℕ) (_ : 0 < k)
      (E_proj : Fin s → Matrix (Fin ((d₁ ^ k) ^ (s * s))) (Fin ((d₁ ^ k) ^ (s * s))) ℂ),
      (∀ b : Fin s, IsOrthProj (E_proj b)) ∧
      (∑ b : Fin s, E_proj b = 1) ∧
      (∀ c b : Fin s,
        0 ≤ (Matrix.trace (E_proj b * matTensorPow (matTensorPow (ρ c) k) (s * s))).re) ∧
      (∀ c : Fin s,
        (∑ b : Fin s,
          (Matrix.trace (E_proj b * matTensorPow (matTensorPow (ρ c) k) (s * s))).re) = 1) ∧
      (∀ c : Fin s,
        1 - (Matrix.trace (E_proj c * matTensorPow (matTensorPow (ρ c) k) (s * s))).re ≤
          η_target) := by
  classical
  have hs_pos : 0 < s := by omega
  have hex_pair : ∀ p : Fin s × Fin s,
      ∃ (U : Matrix (Fin d₁) (Fin d₁) ℂ) (g : Fin d₁ → ℝ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ y : Fin d₁, g y = 0 ∨ g y = 1) ∧
        (p.1 ≠ p.2 →
          (∑ y : Fin d₁, g y * ((Uᴴ * ρ p.2 * U) y y).re) <
          (∑ y : Fin d₁, g y * ((Uᴴ * ρ p.1 * U) y y).re)) := by
    intro ⟨a, b⟩
    by_cases hab : a = b
    · refine ⟨1, fun _ => 0, by simp [conjTranspose_one], by simp [conjTranspose_one],
        fun _ => Or.inl rfl, fun hne => False.elim (hne hab)⟩
    · rcases exists_sep_unitary_and_indicator (ρ a) (ρ b) (hρ_dens a) (hρ_dens b)
        (hρ_dist a b hab) with ⟨U, g, h1, h2, h01, hlt⟩
      exact ⟨U, g, h1, h2, h01, fun _ => hlt⟩
  choose U_p g_p hUp_hU hUp_Uh hgp_01 hgp_sep using hex_pair
  let q_p : (Fin s × Fin s) → Fin s → Fin d₁ → ℝ :=
    fun p c y => (((U_p p)ᴴ * ρ c * (U_p p)) y y).re
  have hqp_nn : ∀ p c y, 0 ≤ q_p p c y := by
    intro p c y
    have hpsd : IsPSD ((U_p p)ᴴ * ρ c * (U_p p)) := by
      have h := (hρ_dens c).1.conj ((U_p p)ᴴ)
      rwa [conjTranspose_conjTranspose] at h
    exact hpsd.diag_re_nonneg y
  have hqp_sum : ∀ p c, ∑ y : Fin d₁, q_p p c y = 1 := by
    intro p c
    have htr : Matrix.trace ((U_p p)ᴴ * ρ c * (U_p p)) = 1 := by
      rw [Matrix.trace_mul_cycle ((U_p p)ᴴ) (ρ c) (U_p p),
          hUp_Uh p, Matrix.one_mul, (hρ_dens c).2]
    have hre := congrArg Complex.re htr
    simpa [q_p, Matrix.trace, Matrix.diag, Complex.re_sum] using hre
  let exp_p : (Fin s × Fin s) → Fin s → ℝ :=
    fun p c => ∑ y : Fin d₁, g_p p y * q_p p c y
  let gap_p : (Fin s × Fin s) → ℝ :=
    fun p => if p.1 = p.2 then 1 else (exp_p p p.1 - exp_p p p.2) / 2
  have hgap_pos : ∀ p : Fin s × Fin s, 0 < gap_p p := by
    intro p
    dsimp [gap_p]
    by_cases h : p.1 = p.2
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hlt := hgp_sep p h
      dsimp [exp_p, q_p]
      linarith
  rcases Finset.exists_min_image Finset.univ gap_p
    ⟨(⟨0, hs_pos⟩, ⟨0, hs_pos⟩), Finset.mem_univ _⟩ with ⟨p_min, _, hΔ_min⟩
  let Δ : ℝ := gap_p p_min
  have hΔ_pos : 0 < Δ := hgap_pos p_min
  have hΔ_le : ∀ p : Fin s × Fin s, Δ ≤ gap_p p :=
    fun p => hΔ_min p (Finset.mem_univ p)
  let K_target : ℝ := max 1 ((2 * (s : ℝ)) / (Δ ^ 2 * η_target))
  let k : ℕ := Nat.ceil K_target
  have hk_ge_target : K_target ≤ (k : ℝ) := Nat.le_ceil K_target
  have hk_pos : 0 < k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := le_trans (le_max_left _ _) hk_ge_target
    exact_mod_cast h1
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let M_pairs : ℕ := s * s
  let D_blk : ℕ := d₁ ^ k
  let blockU : Fin M_pairs → Matrix (Fin D_blk) (Fin D_blk) ℂ :=
    fun m => matTensorPow (U_p (finProdFinEquiv.symm m)) k
  let U_tot : Matrix (Fin (D_blk ^ M_pairs)) (Fin (D_blk ^ M_pairs)) ℂ :=
    prodMat M_pairs blockU
  have hUtot_hU : U_totᴴ * U_tot = 1 := by
    dsimp [U_tot]
    rw [prodMat_conj, prodMat_mul]
    have h1 : (fun m => (blockU m)ᴴ * blockU m) = fun _ => 1 :=
      funext fun m => (matTensorPow_unitary (hUp_hU _) (hUp_Uh _) k).1
    rw [h1, prodMat_one]
  have hUtot_Uh : U_tot * U_totᴴ = 1 := by
    dsimp [U_tot]
    rw [prodMat_conj, prodMat_mul]
    have h1 : (fun m => blockU m * (blockU m)ᴴ) = fun _ => 1 :=
      funext fun m => (matTensorPow_unitary (hUp_hU _) (hUp_Uh _) k).2
    rw [h1, prodMat_one]
  let blockOut : Fin (D_blk ^ M_pairs) → (Fin s × Fin s) → (Fin k → Fin d₁) :=
    fun ω p => tupleEquivPow d₁ k (tupleEquivPow D_blk M_pairs ω (finProdFinEquiv p))
  let τ_p : (Fin s × Fin s) → ℝ := fun p => (exp_p p p.1 + exp_p p p.2) / 2
  let blockPass : Fin (D_blk ^ M_pairs) → (Fin s × Fin s) → Prop :=
    fun ω p => (k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (blockOut ω p t)
  let candAccept : Fin (D_blk ^ M_pairs) → Fin s → Prop :=
    fun ω a => ∀ b : Fin s, b ≠ a → blockPass ω (a, b) ∧ ¬ blockPass ω (b, a)
  have hcand_disj : ∀ (ω : Fin (D_blk ^ M_pairs)) {a₁ a₂ : Fin s},
      candAccept ω a₁ → candAccept ω a₂ → a₁ = a₂ := by
    intro ω a₁ a₂ h1 h2
    by_contra hne
    exact (h2 a₁ hne).2 (h1 a₂ (Ne.symm hne)).1
  let decideClass : Fin (D_blk ^ M_pairs) → Fin s := fun ω =>
    if h : ∃ a : Fin s, candAccept ω a then h.choose else ⟨0, hs_pos⟩
  have hdecide_eq_of_cand : ∀ {ω : Fin (D_blk ^ M_pairs)} {a : Fin s},
      candAccept ω a → decideClass ω = a := by
    intro ω a ha
    have hex : ∃ a' : Fin s, candAccept ω a' := ⟨a, ha⟩
    have hch : decideClass ω = hex.choose := by
      change (if h : ∃ a' : Fin s, candAccept ω a' then h.choose else ⟨0, hs_pos⟩) = hex.choose
      split
      · next h' => exact hcand_disj ω h'.choose_spec hex.choose_spec
      · next hnot => exact False.elim (hnot hex)
    exact hch.trans (hcand_disj ω hex.choose_spec ha)
  let D_ind : Fin s → Matrix (Fin (D_blk ^ M_pairs)) (Fin (D_blk ^ M_pairs)) ℂ :=
    fun b => Matrix.diagonal (fun ω => if decideClass ω = b then (1 : ℂ) else 0)
  let E_proj : Fin s → Matrix (Fin (D_blk ^ M_pairs)) (Fin (D_blk ^ M_pairs)) ℂ :=
    fun b => U_tot * D_ind b * U_totᴴ
  have hE_orth : ∀ b : Fin s, IsOrthProj (E_proj b) := by
    intro b
    have hD_herm : (D_ind b)ᴴ = D_ind b := by
      dsimp [D_ind]
      rw [diagonal_conjTranspose]
      congr 1; funext ω
      by_cases h : decideClass ω = b <;> simp [h]
    have hD_idem : D_ind b * D_ind b = D_ind b := by
      dsimp [D_ind]
      rw [diagonal_mul_diagonal]
      congr 1; funext ω
      by_cases h : decideClass ω = b <;> simp [h]
    refine ⟨?_, ?_⟩
    · dsimp [E_proj]
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hD_herm, Matrix.mul_assoc]
    · dsimp [E_proj]
      calc
        (U_tot * D_ind b * U_totᴴ) * (U_tot * D_ind b * U_totᴴ)
            = U_tot * (D_ind b * (U_totᴴ * U_tot) * D_ind b) * U_totᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U_tot * D_ind b * U_totᴴ := by
              rw [hUtot_hU, Matrix.mul_one, hD_idem]
  have hE_sum : ∑ b : Fin s, E_proj b = 1 := by
    dsimp [E_proj]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hdiag_sum : ∑ b : Fin s, D_ind b = 1 := by
      ext ω₁ ω₂
      rw [Matrix.sum_apply]
      by_cases hω : ω₁ = ω₂
      · subst hω
        simp only [D_ind, diagonal_apply_eq, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single (decideClass ω₁)]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · simp [D_ind, diagonal_apply_ne _ hω, Matrix.one_apply_ne hω]
    rw [hdiag_sum, Matrix.mul_one, hUtot_Uh]
  let ρ_blk : Fin s → Matrix (Fin (D_blk ^ M_pairs)) (Fin (D_blk ^ M_pairs)) ℂ :=
    fun c => matTensorPow (matTensorPow (ρ c) k) M_pairs
  let W_prob : Fin s → Fin (D_blk ^ M_pairs) → ℝ :=
    fun c ω => ∏ m : Fin M_pairs, ∏ t : Fin k,
      q_p (finProdFinEquiv.symm m) c (tupleEquivPow d₁ k (tupleEquivPow D_blk M_pairs ω m) t)
  have hW_prob_nn : ∀ c ω, 0 ≤ W_prob c ω :=
    fun c ω => Finset.prod_nonneg fun m _ => Finset.prod_nonneg fun t _ => hqp_nn _ c _
  have hdiag_Utot_ρ : ∀ (c : Fin s) (ω : Fin (D_blk ^ M_pairs)),
      ((U_totᴴ * ρ_blk c * U_tot) ω ω).re = W_prob c ω := by
    intro c ω
    have hconj_prod : U_totᴴ * ρ_blk c * U_tot =
        prodMat M_pairs (fun m =>
          matTensorPow ((U_p (finProdFinEquiv.symm m))ᴴ * ρ c * U_p (finProdFinEquiv.symm m)) k) := by
      dsimp [U_tot, ρ_blk]
      rw [← prodMat_const (matTensorPow (ρ c) k) M_pairs, prodMat_conj, prodMat_mul, prodMat_mul]
      congr 1; funext m
      exact matTensorPow_conj_mul (U_p (finProdFinEquiv.symm m)) (ρ c) k
    rw [hconj_prod]
    let Ω_tup := tupleEquivPow D_blk M_pairs ω
    have hω_eq : ω = (tupleEquivPow D_blk M_pairs).symm Ω_tup :=
      ((tupleEquivPow D_blk M_pairs).symm_apply_apply ω).symm
    conv_lhs => rw [hω_eq]
    rw [prodMat_apply_tuple]
    have hreal_factors : ∀ m : Fin M_pairs,
        matTensorPow ((U_p (finProdFinEquiv.symm m))ᴴ * ρ c * U_p (finProdFinEquiv.symm m)) k
          (Ω_tup m) (Ω_tup m) =
        ((∏ t : Fin k,
          q_p (finProdFinEquiv.symm m) c (tupleEquivPow d₁ k (Ω_tup m) t) : ℝ) : ℂ) := by
      intro m
      let x_m := tupleEquivPow d₁ k (Ω_tup m)
      have hxm : Ω_tup m = (tupleEquivPow d₁ k).symm x_m :=
        ((tupleEquivPow d₁ k).symm_apply_apply (Ω_tup m)).symm
      conv_lhs => rw [hxm]
      rw [matTensorPow_apply_tuple, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hMH : ((U_p (finProdFinEquiv.symm m))ᴴ * ρ c *
          U_p (finProdFinEquiv.symm m)).IsHermitian := by
        simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
          (hρ_dens c).1.1.eq, Matrix.mul_assoc]
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using isHermitian_diag_im_zero hMH (x_m t)
    simp_rw [hreal_factors, ← Complex.ofReal_prod, Complex.ofReal_re]
    rfl
  have hP_entry_eq : ∀ c b : Fin s,
      (Matrix.trace (E_proj b * ρ_blk c)).re =
        ∑ ω ∈ Finset.univ.filter (fun ω => decideClass ω = b), W_prob c ω := by
    intro c b
    dsimp [E_proj]
    have hcyc : Matrix.trace ((U_tot * D_ind b * U_totᴴ) * ρ_blk c) =
        Matrix.trace (D_ind b * (U_totᴴ * ρ_blk c * U_tot)) := by
      calc
        Matrix.trace ((U_tot * D_ind b * U_totᴴ) * ρ_blk c)
            = Matrix.trace (U_tot * (D_ind b * U_totᴴ * ρ_blk c)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((D_ind b * U_totᴴ * ρ_blk c) * U_tot) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (D_ind b * (U_totᴴ * ρ_blk c * U_tot)) := by
              simp only [Matrix.mul_assoc]
    rw [hcyc]
    let M_c := U_totᴴ * ρ_blk c * U_tot
    change (Matrix.trace (D_ind b * M_c)).re = _
    dsimp [D_ind]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    have h1 : (∑ ω : Fin (D_blk ^ M_pairs),
        ((if decideClass ω = b then (1 : ℂ) else 0) * M_c ω ω).re) =
        ∑ ω : Fin (D_blk ^ M_pairs),
          if decideClass ω = b then W_prob c ω else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : decideClass ω = b
      · simp [h, M_c, hdiag_Utot_ρ c ω]
      · simp [h]
    rw [h1, ← Finset.sum_filter]
  have hP_nonneg : ∀ c b : Fin s, 0 ≤ (Matrix.trace (E_proj b * ρ_blk c)).re := by
    intro c b
    rw [hP_entry_eq]
    exact Finset.sum_nonneg fun ω _ => hW_prob_nn c ω
  have hP_row_sum : ∀ c : Fin s,
      (∑ b : Fin s, (Matrix.trace (E_proj b * ρ_blk c)).re) = 1 := by
    intro c
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hE_sum, Matrix.one_mul]
    have htr : Matrix.trace (ρ_blk c) = 1 := by
      dsimp [ρ_blk]
      rw [matTensorPow_trace, matTensorPow_trace, (hρ_dens c).2, one_pow, one_pow]
    rw [htr, Complex.one_re]
  have hblock_marginal : ∀ (c : Fin s) (p : Fin s × Fin s) (f : (Fin k → Fin d₁) → ℝ),
      (∑ ω : Fin (D_blk ^ M_pairs), W_prob c ω * f (blockOut ω p)) =
        ∑ x : Fin k → Fin d₁, (∏ t : Fin k, q_p p c (x t)) * f x := by
    intro c p f
    let m₀ : Fin M_pairs := finProdFinEquiv p
    have hm₀_symm : finProdFinEquiv.symm m₀ = p := Equiv.symm_apply_apply _ p
    rw [← (tupleEquivPow D_blk M_pairs).symm.sum_comp]
    let esplit := Equiv.piSplitAt m₀ (fun _ : Fin M_pairs => Fin D_blk)
    rw [← esplit.symm.sum_comp, Fintype.sum_prod_type]
    have hfactor : ∀ (z : Fin D_blk) (rest : { m : Fin M_pairs // m ≠ m₀ } → Fin D_blk),
        W_prob c ((tupleEquivPow D_blk M_pairs).symm (esplit.symm (z, rest))) *
          f (blockOut ((tupleEquivPow D_blk M_pairs).symm (esplit.symm (z, rest))) p) =
        ((∏ t : Fin k, q_p p c (tupleEquivPow d₁ k z t)) * f (tupleEquivPow d₁ k z)) *
          (∏ m : { m : Fin M_pairs // m ≠ m₀ },
            ∏ t : Fin k, q_p (finProdFinEquiv.symm m.1) c (tupleEquivPow d₁ k (rest m) t)) := by
      intro z rest
      dsimp [W_prob, blockOut]
      simp only [Equiv.apply_symm_apply]
      have hz_at : esplit.symm (z, rest) m₀ = z := by
        change (esplit (esplit.symm (z, rest))).1 = z
        rw [Equiv.apply_symm_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀), hz_at, hm₀_symm]
      have herase : (∏ m ∈ Finset.univ.erase m₀,
          ∏ t : Fin k, q_p (finProdFinEquiv.symm m) c
            (tupleEquivPow d₁ k (esplit.symm (z, rest) m) t)) =
          ∏ m : { m : Fin M_pairs // m ≠ m₀ },
            ∏ t : Fin k, q_p (finProdFinEquiv.symm m.1) c (tupleEquivPow d₁ k (rest m) t) := by
        let erest : { m : Fin M_pairs // m ∈ Finset.univ.erase m₀ } ≃
            { m : Fin M_pairs // m ≠ m₀ } :=
          { toFun := fun ⟨m, hm⟩ => ⟨m, (Finset.mem_erase.mp hm).1⟩
            invFun := fun ⟨m, hm⟩ => ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Finset.prod_coe_sort (Finset.univ.erase m₀), ← erest.symm.prod_comp]
        refine Fintype.prod_congr _ _ fun ⟨m, hne⟩ => ?_
        have hm_at : esplit.symm (z, rest) m = rest ⟨m, hne⟩ := by
          change (esplit (esplit.symm (z, rest))).2 ⟨m, hne⟩ = rest ⟨m, hne⟩
          rw [Equiv.apply_symm_apply]
        dsimp [erest]
        rw [hm_at]
      rw [herase]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have hrest_one : (∑ rest : { m : Fin M_pairs // m ≠ m₀ } → Fin D_blk,
        ∏ m : { m : Fin M_pairs // m ≠ m₀ },
          ∏ t : Fin k, q_p (finProdFinEquiv.symm m.1) c (tupleEquivPow d₁ k (rest m) t)) = 1 := by
      let G : { m : Fin M_pairs // m ≠ m₀ } → Fin D_blk → ℝ :=
        fun m z => ∏ t : Fin k, q_p (finProdFinEquiv.symm m.1) c (tupleEquivPow d₁ k z t)
      change (∑ rest : { m : Fin M_pairs // m ≠ m₀ } → Fin D_blk, ∏ m, G m (rest m)) = 1
      rw [← Fintype.prod_sum G]
      refine Finset.prod_eq_one fun m _ => ?_
      dsimp [G]
      rw [← (tupleEquivPow d₁ k).symm.sum_comp]
      simp only [Equiv.apply_symm_apply]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (y : Fin d₁) => q_p (finProdFinEquiv.symm m.1) c y)]
      simp [hqp_sum]
    simp_rw [hrest_one, mul_one]
    rw [← (tupleEquivPow d₁ k).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
  have hgp_bounds : ∀ p y, 0 ≤ g_p p y ∧ g_p p y ≤ 1 := by
    intro p y
    rcases hgp_01 p y with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcheb_fail : ∀ (a b : Fin s), a ≠ b →
      (∑ ω ∈ Finset.univ.filter (fun ω => ¬ blockPass ω (a, b)), W_prob a ω) ≤
        1 / ((k : ℝ) * Δ ^ 2) := by
    intro a b hab
    let p : Fin s × Fin s := (a, b)
    have hgap_ge : Δ ≤ (exp_p p a - exp_p p b) / 2 := by
      have h := hΔ_le p; dsimp [gap_p, p] at h; simpa [hab] using h
    let ind : (Fin k → Fin d₁) → ℝ :=
      fun x => if ¬ ((k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (x t)) then 1 else 0
    have hlhs : (∑ ω ∈ Finset.univ.filter (fun ω => ¬ blockPass ω p), W_prob a ω) =
        ∑ ω : Fin (D_blk ^ M_pairs), W_prob a ω * ind (blockOut ω p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [ind, blockPass]
      by_cases h : (k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (blockOut ω p t) <;> simp [h]
    rw [hlhs, hblock_marginal a p ind]
    have hvar := @product_dist_variance_le_card d₁ k (q_p p a) (hqp_nn p a) (hqp_sum p a)
      (g_p p) (fun y => (hgp_bounds p y).1) (fun y => (hgp_bounds p y).2)
    have hpoint : ∀ x : Fin k → Fin d₁,
        ((k : ℝ) * Δ) ^ 2 * ((∏ t : Fin k, q_p p a (x t)) * ind x) ≤
          (∏ t : Fin k, q_p p a (x t)) * (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ^ 2 := by
      intro x
      have hprod_nn : 0 ≤ ∏ t : Fin k, q_p p a (x t) :=
        Finset.prod_nonneg fun t _ => hqp_nn p a (x t)
      dsimp [ind]
      by_cases hpass : (k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (x t)
      · simp only [hpass, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg hprod_nn (sq_nonneg _)
      · simp only [hpass, not_false_eq_true, ↓reduceIte, mul_one]
        have hsum_sub : (∑ t : Fin k, (g_p p (x t) - exp_p p a)) =
            (∑ t : Fin k, g_p p (x t)) - (k : ℝ) * exp_p p a := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        have hdiff_neg : (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ≤ -((k : ℝ) * Δ) := by
          rw [hsum_sub]; dsimp [τ_p, p] at hpass; nlinarith
        have hsq_ge : ((k : ℝ) * Δ) ^ 2 ≤ (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ^ 2 := by
          nlinarith [mul_pos hk_real_pos hΔ_pos]
        calc
          ((k : ℝ) * Δ) ^ 2 * (∏ t : Fin k, q_p p a (x t))
              = (∏ t : Fin k, q_p p a (x t)) * ((k : ℝ) * Δ) ^ 2 := mul_comm _ _
          _ ≤ (∏ t : Fin k, q_p p a (x t)) * (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge hprod_nn
    have hsum_scaled : ((k : ℝ) * Δ) ^ 2 *
        (∑ x : Fin k → Fin d₁, (∏ t : Fin k, q_p p a (x t)) * ind x) ≤ (k : ℝ) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun x _ => hpoint x) hvar
    have hkΔ_pos : 0 < (k : ℝ) * Δ ^ 2 := mul_pos hk_real_pos (pow_pos hΔ_pos 2)
    rw [le_div_iff₀ hkΔ_pos]
    nlinarith
  have hcheb_false_pos : ∀ (b a : Fin s), b ≠ a →
      (∑ ω ∈ Finset.univ.filter (fun ω => blockPass ω (b, a)), W_prob a ω) ≤
        1 / ((k : ℝ) * Δ ^ 2) := by
    intro b a hba
    let p : Fin s × Fin s := (b, a)
    have hgap_ge : Δ ≤ (exp_p p b - exp_p p a) / 2 := by
      have h := hΔ_le p; dsimp [gap_p, p] at h; simpa [hba] using h
    let ind : (Fin k → Fin d₁) → ℝ :=
      fun x => if (k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (x t) then 1 else 0
    have hlhs : (∑ ω ∈ Finset.univ.filter (fun ω => blockPass ω p), W_prob a ω) =
        ∑ ω : Fin (D_blk ^ M_pairs), W_prob a ω * ind (blockOut ω p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [ind, blockPass]
      by_cases h : (k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (blockOut ω p t) <;> simp [h]
    rw [hlhs, hblock_marginal a p ind]
    have hvar := @product_dist_variance_le_card d₁ k (q_p p a) (hqp_nn p a) (hqp_sum p a)
      (g_p p) (fun y => (hgp_bounds p y).1) (fun y => (hgp_bounds p y).2)
    have hpoint : ∀ x : Fin k → Fin d₁,
        ((k : ℝ) * Δ) ^ 2 * ((∏ t : Fin k, q_p p a (x t)) * ind x) ≤
          (∏ t : Fin k, q_p p a (x t)) * (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ^ 2 := by
      intro x
      have hprod_nn : 0 ≤ ∏ t : Fin k, q_p p a (x t) :=
        Finset.prod_nonneg fun t _ => hqp_nn p a (x t)
      dsimp [ind]
      by_cases hpass : (k : ℝ) * τ_p p ≤ ∑ t : Fin k, g_p p (x t)
      · simp only [hpass, ↓reduceIte, mul_one]
        have hsum_sub : (∑ t : Fin k, (g_p p (x t) - exp_p p a)) =
            (∑ t : Fin k, g_p p (x t)) - (k : ℝ) * exp_p p a := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        have hdiff_pos : (k : ℝ) * Δ ≤ ∑ t : Fin k, (g_p p (x t) - exp_p p a) := by
          rw [hsum_sub]; dsimp [τ_p, p] at hpass; nlinarith
        have hsq_ge : ((k : ℝ) * Δ) ^ 2 ≤ (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ^ 2 := by
          nlinarith [mul_pos hk_real_pos hΔ_pos]
        calc
          ((k : ℝ) * Δ) ^ 2 * (∏ t : Fin k, q_p p a (x t))
              = (∏ t : Fin k, q_p p a (x t)) * ((k : ℝ) * Δ) ^ 2 := mul_comm _ _
          _ ≤ (∏ t : Fin k, q_p p a (x t)) * (∑ t : Fin k, (g_p p (x t) - exp_p p a)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge hprod_nn
      · simp only [hpass, ↓reduceIte, mul_zero]
        exact mul_nonneg hprod_nn (sq_nonneg _)
    have hsum_scaled : ((k : ℝ) * Δ) ^ 2 *
        (∑ x : Fin k → Fin d₁, (∏ t : Fin k, q_p p a (x t)) * ind x) ≤ (k : ℝ) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun x _ => hpoint x) hvar
    have hkΔ_pos : 0 < (k : ℝ) * Δ ^ 2 := mul_pos hk_real_pos (pow_pos hΔ_pos 2)
    rw [le_div_iff₀ hkΔ_pos]
    nlinarith
  have h1_sub_Pcc : ∀ c : Fin s,
      1 - (Matrix.trace (E_proj c * ρ_blk c)).re ≤ η_target := by
    intro c
    have hW_tot : ∑ ω : Fin (D_blk ^ M_pairs), W_prob c ω = 1 := by
      have h := hblock_marginal c (c, c) (fun _ => 1)
      simp only [mul_one] at h
      rw [h, ← Fintype.prod_sum (fun (_ : Fin k) (y : Fin d₁) => q_p (c, c) c y)]
      simp [hqp_sum]
    have hcomp : 1 - (Matrix.trace (E_proj c * ρ_blk c)).re =
        ∑ ω ∈ Finset.univ.filter (fun ω => decideClass ω ≠ c), W_prob c ω := by
      rw [← hW_tot, hP_entry_eq c c]
      have hsplit := Finset.sum_filter_add_sum_filter_not
        Finset.univ (fun ω => decideClass ω = c) (W_prob c)
      linarith
    rw [hcomp, Finset.sum_filter]
    have hpoint_union : ∀ ω : Fin (D_blk ^ M_pairs),
        (if decideClass ω ≠ c then W_prob c ω else 0) ≤
          ∑ b ∈ Finset.univ.filter (fun b : Fin s => b ≠ c),
            ((if ¬ blockPass ω (c, b) then W_prob c ω else 0) +
             (if blockPass ω (b, c) then W_prob c ω else 0)) := by
      intro ω
      have hterm_nn : ∀ b : Fin s,
          0 ≤ (if ¬ blockPass ω (c, b) then W_prob c ω else 0) +
              (if blockPass ω (b, c) then W_prob c ω else 0) := by
        intro b
        refine add_nonneg ?_ ?_
        · by_cases h1 : ¬ blockPass ω (c, b) <;> simp [h1, hW_prob_nn c ω]
        · by_cases h2 : blockPass ω (b, c) <;> simp [h2, hW_prob_nn c ω]
      by_cases hdec : decideClass ω = c
      · simp only [ne_eq, hdec, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun b _ => hterm_nn b
      · simp only [ne_eq, hdec, not_false_eq_true, ↓reduceIte]
        have hnot_cand : ¬ candAccept ω c := fun hc => hdec (hdecide_eq_of_cand hc)
        have hex_fail : ∃ b₀ : Fin s, b₀ ≠ c ∧
            ¬ (blockPass ω (c, b₀) ∧ ¬ blockPass ω (b₀, c)) := by
          by_contra hno
          apply hnot_cand
          intro b hb
          by_contra hfail
          exact hno ⟨b, hb, hfail⟩
        rcases hex_fail with ⟨b₀, hb₀_ne, hb₀_fail⟩
        have hb₀_mem : b₀ ∈ Finset.univ.filter (fun b : Fin s => b ≠ c) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀_ne⟩
        refine le_trans ?_ (Finset.single_le_sum (fun b _ => hterm_nn b) hb₀_mem)
        by_cases h1 : blockPass ω (c, b₀)
        · have h2 : blockPass ω (b₀, c) :=
            Classical.not_not.mp fun hn2 => hb₀_fail ⟨h1, hn2⟩
          simp only [h1, not_true_eq_false, ↓reduceIte, h2, zero_add, le_refl]
        · simp only [h1, not_false_eq_true, ↓reduceIte]
          exact le_add_of_nonneg_right
            (by by_cases h2 : blockPass ω (b₀, c) <;> simp [h2, hW_prob_nn c ω])
    have hkΔ_pos : 0 < (k : ℝ) * Δ ^ 2 := mul_pos hk_real_pos (pow_pos hΔ_pos 2)
    have hη_ge : (2 * (s : ℝ)) / ((k : ℝ) * Δ ^ 2) ≤ η_target := by
      have hk_bound : (2 * (s : ℝ)) / (Δ ^ 2 * η_target) ≤ (k : ℝ) :=
        le_trans (le_max_right _ _) hk_ge_target
      have hden_pos : 0 < Δ ^ 2 * η_target := mul_pos (pow_pos hΔ_pos 2) hη_pos
      have hmul : 2 * (s : ℝ) ≤ (k : ℝ) * (Δ ^ 2 * η_target) :=
        (div_le_iff₀ hden_pos).mp hk_bound
      rw [div_le_iff₀ hkΔ_pos]
      nlinarith
    calc
      (∑ ω : Fin (D_blk ^ M_pairs), if decideClass ω ≠ c then W_prob c ω else 0)
          ≤ ∑ ω : Fin (D_blk ^ M_pairs),
              ∑ b ∈ Finset.univ.filter (fun b : Fin s => b ≠ c),
                ((if ¬ blockPass ω (c, b) then W_prob c ω else 0) +
                 (if blockPass ω (b, c) then W_prob c ω else 0)) :=
        Finset.sum_le_sum fun ω _ => hpoint_union ω
      _ = ∑ b ∈ Finset.univ.filter (fun b : Fin s => b ≠ c),
            ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ blockPass ω (c, b)), W_prob c ω) +
             (∑ ω ∈ Finset.univ.filter (fun ω => blockPass ω (b, c)), W_prob c ω)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin s => b ≠ c),
            (1 / ((k : ℝ) * Δ ^ 2) + 1 / ((k : ℝ) * Δ ^ 2)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hne : b ≠ c := (Finset.mem_filter.mp hb).2
        exact add_le_add (hcheb_fail c b (Ne.symm hne)) (hcheb_false_pos b c hne)
      _ ≤ (s : ℝ) * (2 / ((k : ℝ) * Δ ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((Finset.univ.filter (fun b : Fin s => b ≠ c)).card : ℝ) ≤ (s : ℝ) := by
          have h1 : (Finset.univ.filter (fun b : Fin s => b ≠ c)).card ≤ s := by
            simpa only [Finset.card_univ, Fintype.card_fin] using
              Finset.card_le_univ (Finset.univ.filter (fun b : Fin s => b ≠ c))
          exact_mod_cast h1
        have htwo : 1 / ((k : ℝ) * Δ ^ 2) + 1 / ((k : ℝ) * Δ ^ 2) =
            2 / ((k : ℝ) * Δ ^ 2) := by ring
        rw [htwo]
        exact mul_le_mul_of_nonneg_right hcard_le (le_of_lt (div_pos two_pos hkΔ_pos))
      _ = (2 * (s : ℝ)) / ((k : ℝ) * Δ ^ 2) := by ring
      _ ≤ η_target := hη_ge
  exact ⟨k, hk_pos, E_proj, hE_orth, hE_sum, hP_nonneg, hP_row_sum, h1_sub_Pcc⟩

/-- **Finite-Sample Exact Preparation of Faithful Catalyst States**:
    Let `T ⊆ Fin h` be any finite set of indices such that `{X_i}_{i ∈ T}` are pairwise distinct
    density matrices on `ℂ^{d₁}`, and let `{π_i}_{i ∈ T}` be any family of faithful (strictly
    positive definite) density matrices on `ℂ^{d_π}` (`0 < d_π`).
    Then there exist `n₀ ≥ 1` and a common channel `Φ : CPTPMap (d₁ ^ n₀) d_π` such that
    `∀ i ∈ T, Φ.apply (matTensorPow (X i) n₀) = π i`. -/
theorem exists_finite_sample_faithful_prep_cptp {h d₁ d_π : ℕ}
    (hd_π : 0 < d_π)
    (T : Finset (Fin h))
    (X : Experiment h d₁)
    (hX_dens : ∀ i ∈ T, IsDensityMatrix (X i))
    (hX_dist : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → X i ≠ X j)
    (π : Fin h → Matrix (Fin d_π) (Fin d_π) ℂ)
    (hπ_faith : ∀ i ∈ T, IsFaithfulState (π i)) :
    ∃ (n₀ : ℕ) (_ : 0 < n₀) (Φ : CPTPMap (d₁ ^ n₀) d_π),
      ∀ i ∈ T, Φ.apply (matTensorPow (X i) n₀) = π i := by
  classical
  let s : ℕ := T.card
  by_cases hs0 : s = 0
  · have hT_empty : T = ∅ := Finset.card_eq_zero.mp hs0
    refine ⟨1, Nat.one_pos,
      constStateCPTP (d₁ ^ 1) _ (isDensityMatrix_maximally_mixed hd_π), fun i hi => ?_⟩
    rw [hT_empty] at hi
    exact False.elim (Finset.notMem_empty i hi)
  · by_cases hs1 : s = 1
    · rcases Finset.card_eq_one.mp hs1 with ⟨i₀, hTi₀⟩
      have hi₀_mem : i₀ ∈ T := by rw [hTi₀]; exact Finset.mem_singleton_self i₀
      refine ⟨1, Nat.one_pos,
        constStateCPTP (d₁ ^ 1) (π i₀) (hπ_faith i₀ hi₀_mem).isDensityMatrix,
        fun i hi => ?_⟩
      have hieq : i = i₀ := Finset.mem_singleton.mp (hTi₀ ▸ hi)
      rw [hieq, constStateCPTP_apply, matTensorPow_trace, (hX_dens i₀ hi₀_mem).2,
          one_pow, one_smul]
    · have hs_ge2 : 2 ≤ s := by omega
      have hs_pos : 0 < s := by omega
      let eT : Fin s ≃ { i : Fin h // i ∈ T } :=
        (Fintype.equivFinOfCardEq (by simp [s, Fintype.card_subtype])).symm
      let ρ : Fin s → Matrix (Fin d₁) (Fin d₁) ℂ := fun a => X (eT a).1
      let σ : Fin s → Matrix (Fin d_π) (Fin d_π) ℂ := fun a => π (eT a).1
      have hρ_dens : ∀ a : Fin s, IsDensityMatrix (ρ a) :=
        fun a => hX_dens (eT a).1 (eT a).2
      have hσ_faith : ∀ a : Fin s, IsFaithfulState (σ a) :=
        fun a => hπ_faith (eT a).1 (eT a).2
      have hρ_dist : ∀ a b : Fin s, a ≠ b → ρ a ≠ ρ b :=
        fun a b hab => hX_dist (eT a).1 (eT a).2 (eT b).1 (eT b).2
          (fun h => hab (eT.injective (Subtype.ext h)))
      choose μ_c hμc_pos hμc_bounds using fun c : Fin s =>
        exists_faithful_state_quad_bounds hd_π (hσ_faith c)
      rcases Finset.exists_min_image Finset.univ μ_c ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩ with
        ⟨c_min, _, hc_min⟩
      let μ_min : ℝ := μ_c c_min
      have hμ_pos : 0 < μ_min := hμc_pos c_min
      have hμ_le : ∀ c : Fin s, μ_min ≤ μ_c c := fun c => hc_min c (Finset.mem_univ c)
      have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hm_min_pos : 0 < min 1 μ_min := lt_min zero_lt_one hμ_pos
      let η_target : ℝ := min 1 μ_min / (8 * (s : ℝ))
      have hη_pos : 0 < η_target := div_pos hm_min_pos (mul_pos (by norm_num) hs_real_pos)
      rcases exists_disjoint_block_freq_projections hs_ge2 ρ hρ_dens hρ_dist hη_pos with
        ⟨k, hk_pos, E_proj, hE_orth, hE_sum, hP_nn, hP_row, hP_err⟩
      let M_pairs : ℕ := s * s
      let ρ_blk : Fin s → Matrix (Fin ((d₁ ^ k) ^ M_pairs)) (Fin ((d₁ ^ k) ^ M_pairs)) ℂ :=
        fun c => matTensorPow (matTensorPow (ρ c) k) M_pairs
      let P_mat : Matrix (Fin s) (Fin s) ℝ :=
        Matrix.of fun c b => (Matrix.trace (E_proj b * ρ_blk c)).re
      let θ : ℝ := 2 * η_target
      have hθ0 : 0 ≤ θ := mul_nonneg (by norm_num) (le_of_lt hη_pos)
      have hθ_le_half : θ ≤ 1 / 2 := by
        have hm1 : min 1 μ_min ≤ 1 := min_le_left _ _
        have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
        dsimp [θ, η_target]
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) hs_real_pos) (by norm_num)]
        linarith
      have hθ_lt1 : θ < 1 := by linarith
      have hdom : ∀ c : Fin s, ∑ b : Fin s, |(1 - P_mat) c b| ≤ θ := by
        intro c
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
        have hPcc_le1 : P_mat c c ≤ 1 := by
          rw [← hP_row c]
          exact Finset.single_le_sum (fun b _ => hP_nn c b) (Finset.mem_univ c)
        have hdiag_term : |(1 - P_mat) c c| = 1 - P_mat c c := by
          simp only [Matrix.sub_apply, Matrix.one_apply_eq]
          exact abs_of_nonneg (by linarith)
        have hoff_terms : (∑ b ∈ Finset.univ.erase c, |(1 - P_mat) c b|) = 1 - P_mat c c := by
          have h1 : (∑ b ∈ Finset.univ.erase c, |(1 - P_mat) c b|) =
              ∑ b ∈ Finset.univ.erase c, P_mat c b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hne : c ≠ b := (Finset.mem_erase.mp hb).1.symm
            simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, abs_neg]
            exact abs_of_nonneg (hP_nn c b)
          rw [h1]
          have hrow_split :=
            Finset.add_sum_erase Finset.univ (fun b => P_mat c b) (Finset.mem_univ c)
          have hrc : ∑ b : Fin s, P_mat c b = 1 := hP_row c
          linarith
        rw [hdiag_term, hoff_terms]
        have hcc : 1 - P_mat c c ≤ η_target := hP_err c
        dsimp [θ]
        linarith
      rcases exists_stochastic_right_inverse_of_diag_dominant hs_pos P_mat hP_row
          hθ0 hθ_lt1 hdom with ⟨Q_mat, hPQ, hQ_row, hQ_err⟩
      let σ_tilde : Fin s → Matrix (Fin d_π) (Fin d_π) ℂ :=
        fun b => ∑ d : Fin s, ((Q_mat b d : ℝ) : ℂ) • σ d
      have hδ_bound : (s : ℝ) * (θ / (1 - θ)) ≤ μ_min := by
        have hdiv_le : θ / (1 - θ) ≤ 2 * θ := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have h4sθ : (4 * (s : ℝ)) * η_target ≤ μ_min := by
          have hm_μ : min 1 μ_min ≤ μ_min := min_le_right _ _
          dsimp [η_target]
          rw [mul_div_assoc', div_le_iff₀ (mul_pos (by norm_num) hs_real_pos)]
          nlinarith
        calc
          (s : ℝ) * (θ / (1 - θ)) ≤ (s : ℝ) * (2 * θ) :=
            mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hs_real_pos)
          _ = (4 * (s : ℝ)) * η_target := by dsimp [θ]; ring
          _ ≤ μ_min := h4sθ
      have hσ_tilde_dens : ∀ b : Fin s, IsDensityMatrix (σ_tilde b) := by
        intro b
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp only [σ_tilde]
          rw [IsHermitian, conjTranspose_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [conjTranspose_smul, (hσ_faith d).1.isPSD.1.eq]
          simp
        · intro v
          let nv : ℝ := ∑ a : Fin d_π, Complex.normSq (v a)
          have hnv_nn : 0 ≤ nv := Finset.sum_nonneg fun a _ => Complex.normSq_nonneg (v a)
          have hquad_sum : (vecQuad (σ_tilde b) v).re =
              ∑ d : Fin s, Q_mat b d * (vecQuad (σ d) v).re := by
            dsimp only [σ_tilde]
            have hlin : ∀ (S : Finset (Fin s)),
                (vecQuad (∑ d ∈ S, ((Q_mat b d : ℝ) : ℂ) • σ d) v).re =
                  ∑ d ∈ S, Q_mat b d * (vecQuad (σ d) v).re := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp [vecQuad]
              | @insert d₀ S hd₀ ih =>
                rw [Finset.sum_insert hd₀, vecQuad_add, Complex.add_re, vecQuad_smul_real,
                    ih, Finset.sum_insert hd₀]
            exact hlin Finset.univ
          have hsplit_id : (∑ d : Fin s, Q_mat b d * (vecQuad (σ d) v).re) =
              (vecQuad (σ b) v).re +
                ∑ d : Fin s, (Q_mat b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d) *
                  (vecQuad (σ d) v).re := by
            have h1 : (∑ d : Fin s,
                ((1 : Matrix (Fin s) (Fin s) ℝ) b d * (vecQuad (σ d) v).re +
                 (Q_mat b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d) * (vecQuad (σ d) v).re)) =
                ∑ d : Fin s, Q_mat b d * (vecQuad (σ d) v).re :=
              Finset.sum_congr rfl fun d _ => by ring
            rw [Finset.sum_add_distrib] at h1
            have hid_sum : (∑ d : Fin s,
                (1 : Matrix (Fin s) (Fin s) ℝ) b d * (vecQuad (σ d) v).re) =
                (vecQuad (σ b) v).re := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro d _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
              · intro hnot; exact False.elim (hnot (Finset.mem_univ b))
            rw [hid_sum] at h1
            exact h1.symm
          rw [hquad_sum, hsplit_id]
          let δ : ℝ := θ / (1 - θ)
          have hδ_nn : 0 ≤ δ := div_nonneg hθ0 (by linarith)
          have herr_abs : |∑ d : Fin s, (Q_mat b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d) *
              (vecQuad (σ d) v).re| ≤ ((s : ℝ) * δ) * nv := by
            calc
              |∑ d : Fin s, (Q_mat b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d) *
                  (vecQuad (σ d) v).re|
                  ≤ ∑ d : Fin s, |(Q_mat b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d) *
                      (vecQuad (σ d) v).re| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ d : Fin s, |Q_mat b d - (1 : Matrix (Fin s) (Fin s) ℝ) b d| *
                    |(vecQuad (σ d) v).re| :=
                  Finset.sum_congr rfl fun d _ => abs_mul _ _
              _ ≤ ∑ _d : Fin s, δ * nv := by
                  refine Finset.sum_le_sum fun d _ => ?_
                  have hqv_nn : 0 ≤ (vecQuad (σ d) v).re := (hσ_faith d).1.isPSD.2 v
                  have hqv_le : |(vecQuad (σ d) v).re| ≤ nv := by
                    rw [abs_of_nonneg hqv_nn]; exact (hμc_bounds d v).2
                  exact mul_le_mul (hQ_err b d) hqv_le (abs_nonneg _) hδ_nn
              _ = ((s : ℝ) * δ) * nv := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          have herr_ge := (abs_le.mp herr_abs).1
          have hmain_ge : μ_min * nv ≤ (vecQuad (σ b) v).re :=
            le_trans (mul_le_mul_of_nonneg_right (hμ_le b) hnv_nn) (hμc_bounds b v).1
          have hsδ_nv : ((s : ℝ) * δ) * nv ≤ μ_min * nv :=
            mul_le_mul_of_nonneg_right hδ_bound hnv_nn
          linarith
        · dsimp only [σ_tilde]
          rw [trace_sum]
          have hterm : ∀ d : Fin s, Matrix.trace (((Q_mat b d : ℝ) : ℂ) • σ d) =
              ((Q_mat b d : ℝ) : ℂ) := by
            intro d
            rw [Matrix.trace_smul, (hσ_faith d).2, smul_eq_mul, mul_one]
          simp_rw [hterm, ← Complex.ofReal_sum, hQ_row b, Complex.ofReal_one]
      let n₀ : ℕ := k * M_pairs
      have hn₀_pos : 0 < n₀ := Nat.mul_pos hk_pos (Nat.mul_pos hs_pos hs_pos)
      let Φ_mp : CPTPMap ((d₁ ^ k) ^ M_pairs) d_π :=
        measurePrepareOrthCPTP E_proj hE_orth hE_sum σ_tilde hσ_tilde_dens
      let Φ : CPTPMap (d₁ ^ n₀) d_π :=
        Φ_mp.comp (equivCPTP (mulTensorPowEquiv d₁ k M_pairs))
      refine ⟨n₀, hn₀_pos, Φ, fun i hi => ?_⟩
      let c : Fin s := eT.symm ⟨i, hi⟩
      have hc_eq : (eT c).1 = i := by
        change (eT (eT.symm ⟨i, hi⟩)).1 = i
        rw [Equiv.apply_symm_apply]
      have hX_eq : X i = ρ c := by dsimp only [ρ]; rw [hc_eq]
      have hπ_eq : π i = σ c := by dsimp only [σ]; rw [hc_eq]
      rw [hX_eq, hπ_eq]
      dsimp only [Φ]
      rw [CPTPMap.comp_apply, equivCPTP_mulTensorPowEquiv_apply (ρ c) k M_pairs]
      dsimp only [Φ_mp]
      rw [measurePrepareOrthCPTP_apply]
      have htr_real : ∀ b : Fin s,
          Matrix.trace (E_proj b * ρ_blk c) = ((P_mat c b : ℝ) : ℂ) := by
        intro b
        have hpsd_ρ : IsPSD (ρ_blk c) :=
          isPSD_matTensorPow (isPSD_matTensorPow (hρ_dens c).1 k) M_pairs
        have hcyc : Matrix.trace (E_proj b * ρ_blk c) =
            Matrix.trace ((E_proj b) * (ρ_blk c) * (E_proj b)ᴴ) := by
          rw [(hE_orth b).1.eq, Matrix.trace_mul_cycle (E_proj b) (ρ_blk c) (E_proj b),
              (hE_orth b).2]
        have him0 : (Matrix.trace (E_proj b * ρ_blk c)).im = 0 := by
          rw [hcyc]
          exact isHermitian_trace_im_zero (hpsd_ρ.conj (E_proj b)).1
        apply Complex.ext
        · rfl
        · simpa only [Complex.ofReal_im] using him0
      change (∑ b : Fin s, Matrix.trace (E_proj b * ρ_blk c) • σ_tilde b) = σ c
      simp_rw [htr_real]
      dsimp only [σ_tilde]
      simp_rw [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
      rw [Finset.sum_comm]
      have hcollapse : ∀ d : Fin s,
          (∑ b : Fin s, (((P_mat c b * Q_mat b d : ℝ) : ℂ) • σ d)) =
            (((1 : Matrix (Fin s) (Fin s) ℝ) c d : ℝ) : ℂ) • σ d := by
        intro d
        rw [← Finset.sum_smul, ← Complex.ofReal_sum]
        have hcd := congrFun (congrFun hPQ c) d
        rw [Matrix.mul_apply] at hcd
        rw [hcd]
      simp_rw [hcollapse]
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ c))

end CatalystCenterPetz
