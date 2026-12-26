module

public import ZeroInterDuality.SpectralCalculus
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Polynomial-Dimension Symmetric Compression via Finite-Dimensional `*-`Subalgebras (`SymmetricCompression.lean`)

This module proves from first principles that for any `d`-dimensional quantum states `A, B`
and any sample size `n ≥ 1`, the tensor powers `(A^{⊗ n}, B^{⊗ n})` on `(ℂ^d)^{⊗ n}` possess
an exact pair of finite-Kraus `CPTPMap` channels:
- compression `𝒞_n : CPTPMap (d ^ n) D_n` and
- recovery `ℛ_n : CPTPMap D_n (d ^ n)`
with `1 ≤ D_n ≤ (n + 1) ^ (d ^ 2)`, such that:
1. `ℛ_n(𝒞_n(A^{⊗ n})) = A^{⊗ n}` and `ℛ_n(𝒞_n(B^{⊗ n})) = B^{⊗ n}` (lossless round-trip);
2. For all `0 ≤ u, v ≤ 1` with `u + v > 0` (`p = 2 / (u + v)`),
   `schattenNormPow ((𝒞_n(A^{⊗ n}))^{u/2} (𝒞_n(B^{⊗ n}))^{v/2}) p =
    schattenNormPow ((A^{⊗ n})^{u/2} (B^{⊗ n})^{v/2}) p`;
3. At the origin `(u, v) = (0, 0)`,
   `opNorm (supportProj (𝒞_n(A^{⊗ n})) * supportProj (𝒞_n(B^{⊗ n}))) =
    opNorm (supportProj (A^{⊗ n}) * supportProj (B^{⊗ n}))`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ZeroInterDuality

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Unital `*-`Subalgebras of `M_N(ℂ)` and Closure Under Spectral Calculus -/

/-- A subset `𝒜 ⊆ M_N(ℂ)` forming a unital complex `*-`subalgebra. -/
structure IsUnitalStarSubalg {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)) : Prop where
  zero_mem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ 𝒜
  one_mem : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ 𝒜
  add_mem : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → X + Y ∈ 𝒜
  sub_mem : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → X - Y ∈ 𝒜
  smul_mem : ∀ (c : ℂ) {X}, X ∈ 𝒜 → c • X ∈ 𝒜
  mul_mem : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → X * Y ∈ 𝒜
  star_mem : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜

lemma IsUnitalStarSubalg.sum_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (hf : ∀ i ∈ s, f i ∈ 𝒜) :
    (∑ i ∈ s, f i) ∈ 𝒜 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h𝒜.zero_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h𝒜.add_mem (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma IsUnitalStarSubalg.list_prod_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) (L : List (Matrix (Fin N) (Fin N) ℂ))
    (hL : ∀ X ∈ L, X ∈ 𝒜) :
    L.prod ∈ 𝒜 := by
  induction L with
  | nil => simpa using h𝒜.one_mem
  | cons hd tl ih =>
    rw [List.prod_cons]
    exact h𝒜.mul_mem (hL hd (List.mem_cons_self ..))
      (ih (fun X hX => hL X (List.mem_cons_of_mem hd hX)))

lemma IsUnitalStarSubalg.lagrangeListMat_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) (L : List ℝ) (a : ℝ)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ 𝒜) :
    lagrangeListMat L a X ∈ 𝒜 := by
  unfold lagrangeListMat
  refine h𝒜.list_prod_mem _ ?_
  intro M hM
  rcases List.mem_map.mp hM with ⟨b, _, rfl⟩
  exact h𝒜.smul_mem _ (h𝒜.sub_mem hX (h𝒜.smul_mem _ h𝒜.one_mem))

/-- Master spectral closure theorem: for any Hermitian `H ∈ 𝒜` and ANY real function `f : ℝ → ℝ`,
    `U * diag(f ∘ eigenvalues(H)) * Uᴴ ∈ 𝒜`. -/
theorem IsUnitalStarSubalg.spectral_fun_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH_mem : H ∈ 𝒜) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
    U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ ∈ 𝒜 := by
  classical
  let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  let μ : Fin N → ℝ := hH.eigenvalues
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := isHermitian_spectral_eq hH
  let S : Finset ℝ := Finset.univ.image μ
  let nodeList : ℝ → List ℝ := fun a => (S.erase a).toList
  have heq : U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Uᴴ =
      ∑ a ∈ S, ((f a : ℂ) • lagrangeListMat (nodeList a) a H) := by
    rw [hspec]
    have hpull : (∑ a ∈ S, ((f a : ℂ) •
        lagrangeListMat (nodeList a) a (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ))) =
        U * (∑ a ∈ S, Matrix.diagonal
          (fun i => ((f a * lagrangeListReal (nodeList a) a (μ i) : ℝ) : ℂ))) * Uᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [unitary_diag_lagrangeListMat hU hUU μ (nodeList a) a, conj_unitary_diag_smul]
      have hfg : (fun i => (f a : ℂ) * (lagrangeListReal (nodeList a) a (μ i) : ℂ)) =
          (fun i => ((f a * lagrangeListReal (nodeList a) a (μ i) : ℝ) : ℂ)) := by
        ext i; push_cast; rfl
      rw [hfg]
    rw [hpull]
    congr 2
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
      congr 1
      have hμi : μ i ∈ S := Finset.mem_image_of_mem μ (Finset.mem_univ i)
      rw [Finset.sum_eq_single (μ i)]
      · have hnot : μ i ∉ nodeList (μ i) := by
          dsimp [nodeList]; rw [Finset.mem_toList]; exact Finset.notMem_erase _ _
        rw [lagrangeListReal_self _ _ hnot, mul_one]
      · intro a _ hne
        have hmem : μ i ∈ nodeList a := by
          dsimp [nodeList]; rw [Finset.mem_toList]
          exact Finset.mem_erase.mpr ⟨hne.symm, hμi⟩
        rw [lagrangeListReal_eq_zero _ _ _ hmem, mul_zero]
      · intro hnot; exact False.elim (hnot hμi)
    · simp [diagonal_apply_ne _ hij]
  change U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Uᴴ ∈ 𝒜
  rw [heq]
  exact h𝒜.sum_mem S _ fun a _ => h𝒜.smul_mem _ (h𝒜.lagrangeListMat_mem _ a hH_mem)

lemma IsUnitalStarSubalg.matPosRpow_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH_mem : H ∈ 𝒜) (hH : H.IsHermitian) (s : ℝ) :
    matPosRpow H s ∈ 𝒜 := by
  classical
  simp only [matPosRpow, hH, ↓reduceDIte]
  exact h𝒜.spectral_fun_mem hH_mem hH (fun t => if 0 < t then t ^ s else 0)

/-! ## 2. Orthogonal Projections, Integer Rank, and Minimal Projections in `𝒜` -/

/-- An orthogonal projection in `M_N(ℂ)`: Hermitian and idempotent. -/
def IsOrthProj {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

lemma IsOrthProj.isPSD' {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    IsPSD P := by
  have hfac : P = P * Pᴴ := by rw [hP.1.eq, hP.2]
  rw [hfac]
  exact isPSD_mul_conjTranspose P

lemma IsOrthProj.eigenvalue_zero_or_one {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsOrthProj P) (i : Fin N) :
    hP.1.eigenvalues i = 0 ∨ hP.1.eigenvalues i = 1 := by
  let U : Matrix (Fin N) (Fin N) ℂ := hP.1.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hP.1.eigenvectorUnitary
  have hspec := isHermitian_spectral_eq hP.1
  have hsq : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hP.2]
  have hL : Uᴴ * (P * P) * U =
      Matrix.diagonal (fun k => ((hP.1.eigenvalues k * hP.1.eigenvalues k : ℝ) : ℂ)) := by
    conv_lhs => rw [hspec]
    rw [conj_unitary_diag_mul hU]
    have hassoc :
        Uᴴ * (U * Matrix.diagonal (fun k => (hP.1.eigenvalues k : ℂ) * (hP.1.eigenvalues k : ℂ)) * Uᴴ) * U =
        (Uᴴ * U) * Matrix.diagonal (fun k => (hP.1.eigenvalues k : ℂ) * (hP.1.eigenvalues k : ℂ)) * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hU, Matrix.one_mul, Matrix.mul_one]
    congr 1; ext k; simp
  have hR : Uᴴ * P * U = Matrix.diagonal (fun k => (hP.1.eigenvalues k : ℂ)) := by
    conv_lhs => rw [hspec]
    have hassoc :
        Uᴴ * (U * Matrix.diagonal (fun k => (hP.1.eigenvalues k : ℂ)) * Uᴴ) * U =
        (Uᴴ * U) * Matrix.diagonal (fun k => (hP.1.eigenvalues k : ℂ)) * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hU, Matrix.one_mul, Matrix.mul_one]
  rw [hL, hR] at hsq
  have hii := congrArg (fun M => (M i i).re) hsq
  simp only [diagonal_apply_eq, Complex.ofReal_re] at hii
  have hroot : hP.1.eigenvalues i * (hP.1.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hroot with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Exact integer rank of an orthogonal projection `P`: count of unit eigenvalues. -/
def orthProjRank {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : IsOrthProj P) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => hP.1.eigenvalues i = 1)).card

lemma IsOrthProj.trace_eq_rank {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    Matrix.trace P = (orthProjRank P hP : ℂ) := by
  let U : Matrix (Fin N) (Fin N) ℂ := hP.1.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hP.1.eigenvectorUnitary
  conv_lhs => rw [isHermitian_spectral_eq hP.1]
  rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, orthProjRank, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hP.eigenvalue_zero_or_one i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma IsOrthProj.trace_re_eq_rank {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    (Matrix.trace P).re = (orthProjRank P hP : ℝ) := by
  simp [hP.trace_eq_rank]

lemma IsOrthProj.rank_eq_zero_iff {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    orthProjRank P hP = 0 ↔ P = 0 := by
  constructor
  · intro h0
    rw [isHermitian_spectral_eq hP.1]
    have hd0 : Matrix.diagonal (fun i => (hP.1.eigenvalues i : ℂ)) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq, Matrix.zero_apply]
        rcases hP.eigenvalue_zero_or_one i with hz | h1
        · simp [hz]
        · have hmem : i ∈ Finset.univ.filter (fun k => hP.1.eigenvalues k = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
          have hpos : 0 < orthProjRank P hP := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
      · simp [diagonal_apply_ne _ hij]
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  · intro hP0
    have htr := hP.trace_re_eq_rank
    have htr0 : (Matrix.trace P).re = 0 := by rw [hP0, trace_zero, Complex.zero_re]
    rw [htr0] at htr
    exact Nat.cast_eq_zero.mp htr.symm

/-- Orthogonal projection belonging to `𝒜`. -/
def IsProjIn {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ))
    (P : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  P ∈ 𝒜 ∧ IsOrthProj P

private lemma isPSD_list_sum {N : ℕ} (L : List (Matrix (Fin N) (Fin N) ℂ))
    (hL : ∀ x ∈ L, IsPSD x) : IsPSD L.sum := by
  induction L with
  | nil => simpa using isPSD_zero N
  | cons a tl ih =>
    rw [List.sum_cons]
    exact (hL a (List.mem_cons_self ..)).add
      (ih fun x hx => hL x (List.mem_cons_of_mem a hx))

private lemma isPSD_list_sum_sub_mem {N : ℕ} (L : List (Matrix (Fin N) (Fin N) ℂ))
    (hL : ∀ x ∈ L, IsPSD x) {p : Matrix (Fin N) (Fin N) ℂ} (hp : p ∈ L) :
    IsPSD (L.sum - p) := by
  induction L with
  | nil => cases hp
  | cons a tl ih =>
    rcases List.mem_cons.mp hp with hpa | hptl
    · rw [hpa, List.sum_cons, add_sub_cancel_left]
      exact isPSD_list_sum tl (fun x hx => hL x (List.mem_cons_of_mem a hx))
    · rw [List.sum_cons]
      have heq : a + tl.sum - p = a + (tl.sum - p) := by abel
      rw [heq]
      exact (hL a (List.mem_cons_self ..)).add
        (ih (fun x hx => hL x (List.mem_cons_of_mem a hx)) hptl)

private lemma orthProj_mul_eq_of_sub_psd {N : ℕ}
    {Q P : Matrix (Fin N) (Fin N) ℂ} (hQ : IsOrthProj Q) (hP : IsOrthProj P)
    (hsub : IsPSD (Q - P)) : Q * P = P ∧ P * Q = P := by
  have h1Q_H : (1 - Q).IsHermitian := isHermitian_one.sub hQ.1
  have h1Q_Q : (1 - Q) * Q * (1 - Q)ᴴ = 0 := by
    rw [h1Q_H.eq, Matrix.sub_mul, Matrix.one_mul, hQ.2, sub_self, Matrix.zero_mul]
  have h1QP : (1 - Q) * P = 0 := by
    let A : Matrix (Fin N) (Fin N) ℂ := (1 - Q) * P
    change A = 0
    ext i j
    have hex2 : (1 - Q) * (Q - P) * (1 - Q)ᴴ = ((-1 : ℝ) : ℂ) • (A * Aᴴ) := by
      have hPP : P = P * Pᴴ := by rw [hP.1.eq, hP.2]
      dsimp [A]
      conv_lhs => rw [Matrix.mul_sub, Matrix.sub_mul, h1Q_Q, zero_sub]
      conv_lhs => rw [hPP]
      rw [conjTranspose_mul]
      simp [Matrix.mul_assoc]
    have hd2 := (hsub.conj (1 - Q)).2 (Pi.single i 1)
    rw [hex2, vecQuad_smul_real] at hd2
    have hd' : 0 ≤ -(vecQuad (A * Aᴴ) (Pi.single i 1)).re := by linarith
    rw [vecQuad_stdBasis] at hd'
    have hge := (isPSD_mul_conjTranspose A).diag_re_nonneg i
    have hz0 : ((A * Aᴴ) i i).re = 0 := le_antisymm (by linarith) hge
    have hsum_sq : ((A * Aᴴ) i i).re = ∑ k : Fin N, Complex.normSq (A i k) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        self_mul_conj_eq_normSq, Complex.ofReal_re]
    rw [hsum_sq] at hz0
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Complex.normSq_nonneg _)).mp hz0 j (Finset.mem_univ j))
  have hQP : Q * P = P := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h1QP
    exact (sub_eq_zero.mp h1QP).symm
  have hPQ : P * Q = P := by
    have h1 := congrArg Matrix.conjTranspose hQP
    rw [conjTranspose_mul, hP.1.eq, hQ.1.eq] at h1
    exact h1
  exact ⟨hQP, hPQ⟩

/-- Minimal nonzero orthogonal projection in `𝒜`. -/
def IsMinProjIn {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ))
    (p : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsProjIn 𝒜 p ∧ p ≠ 0 ∧
    ∀ q : Matrix (Fin N) (Fin N) ℂ, IsProjIn 𝒜 q → q ≠ 0 → p * q = q → q = p

lemma exists_minProj_list_of_projIn {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) :
    ∀ (rk : ℕ) (P : Matrix (Fin N) (Fin N) ℂ) (hP : IsProjIn 𝒜 P),
      orthProjRank P hP.2 ≤ rk →
      ∃ L : List (Matrix (Fin N) (Fin N) ℂ),
        (∀ p ∈ L, IsMinProjIn 𝒜 p) ∧
        L.Pairwise (fun p q => p * q = 0 ∧ q * p = 0) ∧
        L.sum = P := by
  intro rk
  induction rk with
  | zero =>
    intro P hP hrk
    have h0 : P = 0 := (hP.2.rank_eq_zero_iff).mp (Nat.eq_zero_of_le_zero hrk)
    refine ⟨[], by simp, List.Pairwise.nil, by simp [h0]⟩
  | succ rk ih =>
    intro P hP hrk
    by_cases hP0 : P = 0
    · refine ⟨[], by simp, List.Pairwise.nil, by simp [hP0]⟩
    · by_cases hmin : IsMinProjIn 𝒜 P
      · refine ⟨[P], ?_, by simp, by simp⟩
        intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hmin
      · have hnot : ∃ q, IsProjIn 𝒜 q ∧ q ≠ 0 ∧ P * q = q ∧ q ≠ P := by
          unfold IsMinProjIn at hmin
          by_contra hall
          apply hmin
          refine ⟨hP, hP0, fun q hq hq0 hpq => ?_⟩
          by_contra hne
          exact hall ⟨q, hq, hq0, hpq, hne⟩
        rcases hnot with ⟨q, hq, hq0, hPq, hqne⟩
        have hqP : q * P = q := by
          have h1 := congrArg Matrix.conjTranspose hPq
          rw [conjTranspose_mul, hq.2.1.eq, hP.2.1.eq] at h1
          exact h1
        let r := P - q
        have hr_proj : IsProjIn 𝒜 r := by
          refine ⟨h𝒜.sub_mem hP.1 hq.1, hP.2.1.sub hq.2.1, ?_⟩
          dsimp [r]
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.2.2, hPq, hqP, hq.2.2, sub_self,
            sub_zero]
        have hr0 : r ≠ 0 := fun h => hqne (sub_eq_zero.mp h).symm
        have hqr : q * r = 0 := by
          dsimp [r]; rw [Matrix.mul_sub, hqP, hq.2.2, sub_self]
        have hrq : r * q = 0 := by
          dsimp [r]; rw [Matrix.sub_mul, hPq, hq.2.2, sub_self]
        have hrk_sum : orthProjRank P hP.2 = orthProjRank q hq.2 + orthProjRank r hr_proj.2 := by
          have hPeq : P = q + r := by dsimp [r]; abel
          have htr : (Matrix.trace P).re = (Matrix.trace q).re + (Matrix.trace r).re := by
            conv_lhs => rw [hPeq]
            rw [trace_add, Complex.add_re]
          rw [hP.2.trace_re_eq_rank, hq.2.trace_re_eq_rank, hr_proj.2.trace_re_eq_rank] at htr
          exact_mod_cast htr
        have hq_pos : 0 < orthProjRank q hq.2 :=
          Nat.pos_of_ne_zero fun hz => hq0 (hq.2.rank_eq_zero_iff.mp hz)
        have hr_pos : 0 < orthProjRank r hr_proj.2 :=
          Nat.pos_of_ne_zero fun hz => hr0 (hr_proj.2.rank_eq_zero_iff.mp hz)
        rcases ih q hq (by omega) with ⟨L₁, hmin₁, hpw₁, hsum₁⟩
        rcases ih r hr_proj (by omega) with ⟨L₂, hmin₂, hpw₂, hsum₂⟩
        have hleft_q : ∀ p ∈ L₁, q * p = p ∧ p * q = p := by
          intro p hp
          have hsum_rem : IsPSD (q - p) := by
            rw [← hsum₁]
            exact isPSD_list_sum_sub_mem L₁ (fun x hx => (hmin₁ x hx).1.2.isPSD') hp
          exact orthProj_mul_eq_of_sub_psd hq.2 (hmin₁ p hp).1.2 hsum_rem
        have hleft_r : ∀ p₂ ∈ L₂, r * p₂ = p₂ ∧ p₂ * r = p₂ := by
          intro p₂ hp₂
          have hsum_rem : IsPSD (r - p₂) := by
            rw [← hsum₂]
            exact isPSD_list_sum_sub_mem L₂ (fun x hx => (hmin₂ x hx).1.2.isPSD') hp₂
          exact orthProj_mul_eq_of_sub_psd hr_proj.2 (hmin₂ p₂ hp₂).1.2 hsum_rem
        refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hmin₁ p h1
          · exact hmin₂ p h2
        · rw [List.pairwise_append]
          refine ⟨hpw₁, hpw₂, fun p₁ hp₁ p₂ hp₂ => ⟨?_, ?_⟩⟩
          · rw [← (hleft_q p₁ hp₁).2, ← (hleft_r p₂ hp₂).1]
            calc
              (p₁ * q) * (r * p₂) = p₁ * (q * r) * p₂ := by simp [Matrix.mul_assoc]
              _ = 0 := by rw [hqr]; simp
          · rw [← (hleft_r p₂ hp₂).2, ← (hleft_q p₁ hp₁).1]
            calc
              (p₂ * r) * (q * p₁) = p₂ * (r * q) * p₁ := by simp [Matrix.mul_assoc]
              _ = 0 := by rw [hrq]; simp
        · rw [List.sum_append, hsum₁, hsum₂]
          dsimp [r]; abel

/-! ## 3. Corner Scalar Property `p 𝒜 p = ℂ p` and Matrix-Unit Partial Isometries -/

lemma minProj_corner_hermitian_eq_smul {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {p : Matrix (Fin N) (Fin N) ℂ} (hp : IsMinProjIn 𝒜 p)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH_mem : H ∈ 𝒜) (hH : H.IsHermitian)
    (hpH : p * H = H) (hHp : H * p = H) :
    ∃ μ : ℝ, H = (μ : ℂ) • p := by
  by_cases hH0 : H = 0
  · exact ⟨0, by simp [hH0]⟩
  · -- Pick a nonzero eigenvalue `μ ≠ 0` of `H`
    let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hH.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.eigenvectorUnitary
    have hspec := isHermitian_spectral_eq hH
    have hex_ev : ∃ i₀ : Fin N, hH.eigenvalues i₀ ≠ 0 := by
      by_contra hall
      apply hH0
      rw [hspec]
      have hd0 : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have hi0 : hH.eigenvalues i = 0 := by
            by_contra hne; exact hall ⟨i, hne⟩
          simp [hi0]
        · simp [diagonal_apply_ne _ hij]
      rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
    rcases hex_ev with ⟨i₀, hμ0⟩
    let μ := hH.eigenvalues i₀
    let E : Matrix (Fin N) (Fin N) ℂ :=
      U * Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ
    have hE_mem : E ∈ 𝒜 :=
      h𝒜.spectral_fun_mem hH_mem hH (fun t => if t = μ then 1 else 0)
    have hE_proj : IsOrthProj E := by
      refine ⟨?_, ?_⟩
      · exact (isPSD_diagonal_of_nonneg
          (fun i => if hH.eigenvalues i = μ then (1 : ℝ) else 0)
          (fun i => by split_ifs <;> norm_num)).conj U |>.1
      · dsimp [E]
        rw [conj_unitary_diag_mul hU]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [diagonal_apply_eq]; split_ifs <;> simp
        · simp [diagonal_apply_ne _ hij]
    have hE_ne0 : E ≠ 0 := by
      intro h0
      have htr : (Matrix.trace E).re =
          ∑ i : Fin N, (if hH.eigenvalues i = μ then (1 : ℝ) else 0) := by
        dsimp [E]
        rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag]
      have hpos : 0 < (Matrix.trace E).re := by
        rw [htr]
        exact Finset.sum_pos' (fun i _ => by split_ifs <;> norm_num)
          ⟨i₀, Finset.mem_univ i₀, by simp [μ]⟩
      rw [h0, trace_zero, Complex.zero_re] at hpos
      linarith
    -- Factor `E = H * G`, so `p * E = p * H * G = H * G = E`!
    let G : Matrix (Fin N) (Fin N) ℂ :=
      U * Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then μ⁻¹ else 0 : ℝ) : ℂ)) * Uᴴ
    have hHG : H * G = E := by
      conv_lhs => rw [hspec]
      dsimp [G, E]
      rw [conj_unitary_diag_mul hU]
      have hfg : (fun i : Fin N => (hH.eigenvalues i : ℂ) *
          ((if hH.eigenvalues i = μ then μ⁻¹ else 0 : ℝ) : ℂ)) =
          (fun i : Fin N => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
        ext i
        have hμ_ne : μ ≠ 0 := hμ0
        by_cases hi : hH.eigenvalues i = μ
        · simp only [hi, ↓reduceIte]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hμ_ne]
        · simp [hi]
      rw [hfg]
    have hpE : p * E = E := by
      rw [← hHG, ← Matrix.mul_assoc, hpH]
    have hEp : E = p := hp.2.2 E ⟨hE_mem, hE_proj⟩ hE_ne0 hpE
    -- Now `(H - μ • 1) * E = 0`, and `E = p`, `H * p = H` gives `H = μ • p`!
    have hHE : H * E = (μ : ℂ) • E := by
      conv_lhs => rw [hspec]
      change (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ) =
        (μ : ℂ) • (U * Matrix.diagonal (fun i => ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ)
      rw [conj_unitary_diag_mul hU, conj_unitary_diag_smul U (μ : ℂ)]
      have hfg : (fun i : Fin N => (hH.eigenvalues i : ℂ) *
          ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) =
          (fun i : Fin N => (μ : ℂ) *
            ((if hH.eigenvalues i = μ then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
        ext i
        by_cases hi : hH.eigenvalues i = μ
        · simp [hi]
        · simp [hi]
      rw [hfg]
    rw [hEp, hHp] at hHE
    exact ⟨μ, hHE⟩

/-- Corner scalar theorem: for any minimal projection `p ∈ 𝒜` and ANY `M ∈ 𝒜`,
    `p M p = (Tr(p M p) / Tr(p)) • p`. -/
theorem minProj_corner_eq_smul {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {p : Matrix (Fin N) (Fin N) ℂ} (hp : IsMinProjIn 𝒜 p)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ 𝒜) :
    p * M * p = (Matrix.trace (p * M * p) / Matrix.trace p) • p := by
  let Y := p * M * p
  have hY_mem : Y ∈ 𝒜 := h𝒜.mul_mem (h𝒜.mul_mem hp.1.1 hM) hp.1.1
  have hpY : p * Y = Y := by
    dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.1.2.2]
  have hYp : Y * p = Y := by
    dsimp [Y]; rw [Matrix.mul_assoc, hp.1.2.2]
  have hpYH : p * Yᴴ = Yᴴ := by
    have h := congrArg Matrix.conjTranspose hYp
    rw [conjTranspose_mul, hp.1.2.1.eq] at h; exact h
  have hYHp : Yᴴ * p = Yᴴ := by
    have h := congrArg Matrix.conjTranspose hpY
    rw [conjTranspose_mul, hp.1.2.1.eq] at h; exact h
  let H₁ : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (Y + Yᴴ)
  let H₂ : Matrix (Fin N) (Fin N) ℂ := (- Complex.I / 2) • (Y - Yᴴ)
  have hH₁_mem : H₁ ∈ 𝒜 := h𝒜.smul_mem _ (h𝒜.add_mem hY_mem (h𝒜.star_mem hY_mem))
  have hH₂_mem : H₂ ∈ 𝒜 := h𝒜.smul_mem _ (h𝒜.sub_mem hY_mem (h𝒜.star_mem hY_mem))
  have hH₁_H : H₁.IsHermitian := by
    dsimp [H₁]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    simp [add_comm]
  have hH₂_H : H₂.IsHermitian := by
    dsimp [H₂]
    have hc : star (-Complex.I / 2) = Complex.I / 2 := by
      change (starRingEnd ℂ) (-Complex.I * ((2 : ℝ) : ℂ)⁻¹) = Complex.I / 2
      rw [map_mul, map_neg, Complex.conj_I, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hc]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hpH₁ : p * H₁ = H₁ := by
    dsimp [H₁]; rw [Matrix.mul_smul, Matrix.mul_add, hpY, hpYH]
  have hH₁p : H₁ * p = H₁ := by
    dsimp [H₁]; rw [Matrix.smul_mul, Matrix.add_mul, hYp, hYHp]
  have hpH₂ : p * H₂ = H₂ := by
    dsimp [H₂]; rw [Matrix.mul_smul, Matrix.mul_sub, hpY, hpYH]
  have hH₂p : H₂ * p = H₂ := by
    dsimp [H₂]; rw [Matrix.smul_mul, Matrix.sub_mul, hYp, hYHp]
  rcases minProj_corner_hermitian_eq_smul h𝒜 hp hH₁_mem hH₁_H hpH₁ hH₁p with ⟨μ₁, hμ₁⟩
  rcases minProj_corner_hermitian_eq_smul h𝒜 hp hH₂_mem hH₂_H hpH₂ hH₂p with ⟨μ₂, hμ₂⟩
  have hY_decomp : Y = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
      have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = (1 / 2 : ℂ) := by rw [h]; ring
    rw [← mul_assoc, hI2]
    push_cast
    ring
  let c : ℂ := (μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)
  have hYc : Y = c • p := by
    rw [hY_decomp, hμ₁, hμ₂, smul_smul, ← add_smul]
  have htrp_ne : Matrix.trace p ≠ 0 := by
    intro h0
    have hrk0 : orthProjRank p hp.1.2 = 0 := by
      have hre := hp.1.2.trace_re_eq_rank
      rw [h0, Complex.zero_re] at hre
      exact Nat.cast_eq_zero.mp hre.symm
    exact hp.2.1 (hp.1.2.rank_eq_zero_iff.mp hrk0)
  have hc_eq : Matrix.trace Y / Matrix.trace p = c := by
    rw [hYc, trace_smul, smul_eq_mul, mul_div_cancel_right₀ _ htrp_ne]
  dsimp [Y] at hYc hc_eq ⊢
  rw [hc_eq, hYc]

/-! ## 4. Explicit Kraus Compression & Recovery for Any Unital `*-`Subalgebra `𝒜 ⊆ M_N(ℂ)` -/

/-- Package of lossless `CPTPMap` compression & recovery from `N` to `D` (`1 ≤ D`) preserving
    two-parameter Schatten `p`-norms and support-projection operator norms on `𝒜`. -/
structure StarSubalgCompression {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)) where
  D : ℕ
  hD_pos : 0 < D
  compress : CPTPMap N D
  recover : CPTPMap D N
  projFamily : Fin D → Matrix (Fin N) (Fin N) ℂ
  proj_mem : ∀ r : Fin D, projFamily r ∈ 𝒜
  proj_ne_zero : ∀ r : Fin D, projFamily r ≠ 0
  proj_mul : ∀ r s : Fin D, projFamily r * projFamily s = if r = s then projFamily r else 0
  round_trip : ∀ M ∈ 𝒜, recover.apply (compress.apply M) = M
  preserve_schatten :
    ∀ {A B : Matrix (Fin N) (Fin N) ℂ}, A ∈ 𝒜 → B ∈ 𝒜 → IsPSD A → IsPSD B →
      ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → 0 < u + v →
        schattenNormPow (matPosRpow (compress.apply A) (u / 2) *
          matPosRpow (compress.apply B) (v / 2)) (2 / (u + v)) =
        schattenNormPow (matPosRpow A (u / 2) * matPosRpow B (v / 2)) (2 / (u + v))
  preserve_origin_opNorm :
    ∀ {A B : Matrix (Fin N) (Fin N) ℂ}, A ∈ 𝒜 → B ∈ 𝒜 → IsPSD A → IsPSD B →
      opNorm (supportProj (compress.apply A) * supportProj (compress.apply B)) =
      opNorm (supportProj A * supportProj B)

theorem exists_starSubalgCompression {N : ℕ} (hN : 0 < N)
    {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)} (h𝒜 : IsUnitalStarSubalg 𝒜) :
    Nonempty (StarSubalgCompression 𝒜) := by
  classical
  have h1_proj : IsProjIn 𝒜 (1 : Matrix (Fin N) (Fin N) ℂ) :=
    ⟨h𝒜.one_mem, isHermitian_one, Matrix.mul_one 1⟩
  rcases exists_minProj_list_of_projIn h𝒜 (orthProjRank 1 h1_proj.2) 1 h1_proj (le_refl _) with
    ⟨L, hL_min, hL_pw, hL_sum⟩
  let m : ℕ := L.length
  have hm_pos : 0 < m := by
    by_contra hm0
    have hLnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hm0)
    rw [hLnil, List.sum_nil] at hL_sum
    have h10 := congrFun (congrFun hL_sum ⟨0, hN⟩) ⟨0, hN⟩
    simp at h10
  let p : Fin m → Matrix (Fin N) (Fin N) ℂ := fun r => L.get r
  have hp_min : ∀ r : Fin m, IsMinProjIn 𝒜 (p r) := fun r => hL_min _ (List.get_mem L r)
  have hp_mul : ∀ r s : Fin m, p r * p s = if r = s then p r else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; simp [(hp_min r).1.2.2]
    · simp only [hrs, ↓reduceIte]
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · exact (List.pairwise_iff_get.mp hL_pw r s hlt).1
      · exact (List.pairwise_iff_get.mp hL_pw s r hgt).2
  have hp_sum : ∑ r : Fin m, p r = 1 := by
    have hls' : ∀ (K : List (Matrix (Fin N) (Fin N) ℂ)),
        K.sum = ∑ r : Fin K.length, K.get r := by
      intro K
      induction K with
      | nil => simp
      | cons hd tl ih =>
        rw [List.sum_cons, ih]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        rfl
    rw [← hL_sum, hls' L]
  -- Equivalence relation `rel r s := ∃ X ∈ 𝒜, p r * X * p s ≠ 0`
  let rel : Fin m → Fin m → Prop := fun r s => ∃ X ∈ 𝒜, p r * X * p s ≠ 0
  have hrel_refl : ∀ r, rel r r := fun r =>
    ⟨1, h𝒜.one_mem, by rw [Matrix.mul_one, (hp_min r).1.2.2]; exact (hp_min r).2.1⟩
  have hrel_symm : ∀ {r s}, rel r s → rel s r := by
    intro r s ⟨X, hX, hne⟩
    refine ⟨Xᴴ, h𝒜.star_mem hX, fun h0 => hne ?_⟩
    have h := congrArg Matrix.conjTranspose h0
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (hp_min r).1.2.1.eq, (hp_min s).1.2.1.eq, conjTranspose_zero] at h
    simpa [Matrix.mul_assoc] using h
  have hrel_trans : ∀ {r s t}, rel r s → rel s t → rel r t := by
    intro r s t ⟨X, hX, hne₁⟩ ⟨Y, hY, hne₂⟩
    let A := p r * X * p s
    let B := p s * Y * p t
    have hAHA_mem : Xᴴ * p r * X ∈ 𝒜 :=
      h𝒜.mul_mem (h𝒜.mul_mem (h𝒜.star_mem hX) (hp_min r).1.1) hX
    have hAHA : Aᴴ * A = p s * (Xᴴ * p r * X) * p s := by
      dsimp [A]
      rw [conjTranspose_mul, conjTranspose_mul, (hp_min r).1.2.1.eq, (hp_min s).1.2.1.eq]
      calc
        p s * (Xᴴ * p r) * (p r * X * p s)
            = p s * (Xᴴ * (p r * p r) * X) * p s := by simp [Matrix.mul_assoc]
        _ = p s * (Xᴴ * p r * X) * p s := by rw [(hp_min r).1.2.2]
    have hcorner := minProj_corner_eq_smul h𝒜 (hp_min s) hAHA_mem
    rw [← hAHA] at hcorner
    let c : ℂ := Matrix.trace (Aᴴ * A) / Matrix.trace (p s)
    have hc_ne : c ≠ 0 := by
      have htrA_pos : 0 < (Matrix.trace (Aᴴ * A)).re := by
        by_contra hnp
        have htr0 : (Matrix.trace (Aᴴ * A)).re = 0 :=
          le_antisymm (not_lt.mp hnp) (isPSD_conjTranspose_mul A).trace_re_nonneg
        have hA0 : A = 0 := by
          ext i j
          have hsum : (Matrix.trace (Aᴴ * A)).re =
              ∑ k : Fin N, ∑ l : Fin N, Complex.normSq (A l k) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
              Complex.re_sum, conj_mul_self_eq_normSq, Complex.ofReal_re]
          rw [hsum] at htr0
          have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
            Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)).mp htr0 j (Finset.mem_univ j)
          have hl0 := (Finset.sum_eq_zero_iff_of_nonneg
            (fun l _ => Complex.normSq_nonneg _)).mp hk0 i (Finset.mem_univ i)
          exact Complex.normSq_eq_zero.mp hl0
        exact hne₁ hA0
      have htrA_ne : Matrix.trace (Aᴴ * A) ≠ 0 := fun h0 => by
        rw [h0, Complex.zero_re] at htrA_pos; linarith
      have htrps_ne : Matrix.trace (p s) ≠ 0 := fun h0 => by
        have hrk := (hp_min s).1.2.trace_re_eq_rank
        rw [h0, Complex.zero_re] at hrk
        exact (hp_min s).2.1 ((hp_min s).1.2.rank_eq_zero_iff.mp (Nat.cast_eq_zero.mp hrk.symm))
      exact div_ne_zero htrA_ne htrps_ne
    refine ⟨X * p s * Y, h𝒜.mul_mem (h𝒜.mul_mem hX (hp_min s).1.1) hY, ?_⟩
    intro hprod0
    have hAB : A * B = 0 := by
      dsimp [A, B]
      calc
        (p r * X * p s) * (p s * Y * p t)
            = p r * X * (p s * p s) * Y * p t := by simp [Matrix.mul_assoc]
        _ = p r * (X * p s * Y) * p t := by rw [(hp_min s).1.2.2]; simp [Matrix.mul_assoc]
        _ = 0 := hprod0
    have hBB : (A * B)ᴴ * (A * B) = c • (Bᴴ * B) := by
      rw [conjTranspose_mul]
      calc
        Bᴴ * Aᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by simp [Matrix.mul_assoc]
        _ = Bᴴ * (c • p s) * B := by rw [hcorner]
        _ = c • (Bᴴ * (p s * B)) := by
              rw [mul_smul_comm, smul_mul_assoc]; simp [Matrix.mul_assoc]
        _ = c • (Bᴴ * B) := by
              have hpsB : p s * B = B := by
                dsimp [B]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hp_min s).1.2.2]
              rw [hpsB]
    rw [hAB, conjTranspose_zero, Matrix.zero_mul] at hBB
    have hBHB0 : Bᴴ * B = 0 := by
      rcases smul_eq_zero.mp hBB.symm with hc0 | hb0
      · exact False.elim (hc_ne hc0)
      · exact hb0
    apply hne₂
    ext i j
    have hii := congrArg (fun M => (M j j).re) hBHB0
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      conj_mul_self_eq_normSq, Complex.ofReal_re, Matrix.zero_apply, Complex.zero_re] at hii
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Complex.normSq_nonneg _)).mp hii i (Finset.mem_univ i))
  -- Canonical class representative `rep r : Fin m` = minimum index equivalent to `r`
  let classSet : Fin m → Finset (Fin m) := fun r => Finset.univ.filter (fun s => rel r s)
  have hclass_ne : ∀ r, (classSet r).Nonempty := fun r =>
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrel_refl r⟩⟩
  let rep : Fin m → Fin m := fun r => (classSet r).min' (hclass_ne r)
  have hrel_rep : ∀ r, rel r (rep r) := fun r =>
    (Finset.mem_filter.mp ((classSet r).min'_mem (hclass_ne r))).2
  have hrep_eq_iff : ∀ r s, rep r = rep s ↔ rel r s := by
    intro r s
    constructor
    · intro heq
      have h1 := hrel_rep r
      have h2 := hrel_rep s
      rw [← heq] at h2
      exact hrel_trans h1 (hrel_symm h2)
    · intro hrs
      have hset : classSet r = classSet s := by
        ext t
        simp only [classSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hrt => hrel_trans (hrel_symm hrs) hrt, fun hst => hrel_trans hrs hst⟩
      dsimp [rep]
      congr 1
  have hrep_idem : ∀ r, rep (rep r) = rep r := fun r =>
    (hrep_eq_iff (rep r) r).mpr (hrel_symm (hrel_rep r))
  -- Partial isometries `v r ∈ 𝒜` with `v r = p r * v r * p (rep r)`, `(v r)ᴴ * v r = p (rep r)`,
  -- and `v r * (v r)ᴴ = p r`!
  have hex_v : ∀ r : Fin m, ∃ vr : Matrix (Fin N) (Fin N) ℂ,
      vr ∈ 𝒜 ∧ p r * vr = vr ∧ vr * p (rep r) = vr ∧
      vrᴴ * vr = p (rep r) ∧ vr * vrᴴ = p r := by
    intro r
    rcases hrel_rep r with ⟨X, hX, hne⟩
    let A := p r * X * p (rep r)
    have hA_mem : A ∈ 𝒜 := h𝒜.mul_mem (h𝒜.mul_mem (hp_min r).1.1 hX) (hp_min (rep r)).1.1
    have hAHA_mem : Xᴴ * p r * X ∈ 𝒜 :=
      h𝒜.mul_mem (h𝒜.mul_mem (h𝒜.star_mem hX) (hp_min r).1.1) hX
    have hAHA : Aᴴ * A = p (rep r) * (Xᴴ * p r * X) * p (rep r) := by
      dsimp [A]
      rw [conjTranspose_mul, conjTranspose_mul, (hp_min r).1.2.1.eq, (hp_min (rep r)).1.2.1.eq]
      calc
        p (rep r) * (Xᴴ * p r) * (p r * X * p (rep r))
            = p (rep r) * (Xᴴ * (p r * p r) * X) * p (rep r) := by simp [Matrix.mul_assoc]
        _ = p (rep r) * (Xᴴ * p r * X) * p (rep r) := by rw [(hp_min r).1.2.2]
    have hcorner := minProj_corner_eq_smul h𝒜 (hp_min (rep r)) hAHA_mem
    rw [← hAHA] at hcorner
    have htr_p_pos : 0 < (Matrix.trace (p (rep r))).re := by
      rw [(hp_min (rep r)).1.2.trace_re_eq_rank]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz =>
        (hp_min (rep r)).2.1 ((hp_min (rep r)).1.2.rank_eq_zero_iff.mp hz))
    have htr_A_pos : 0 < (Matrix.trace (Aᴴ * A)).re := by
      by_contra hnp
      have htr0 : (Matrix.trace (Aᴴ * A)).re = 0 :=
        le_antisymm (not_lt.mp hnp) (isPSD_conjTranspose_mul A).trace_re_nonneg
      apply hne
      ext i j
      have hsum : (Matrix.trace (Aᴴ * A)).re =
          ∑ k : Fin N, ∑ l : Fin N, Complex.normSq (A l k) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
          Complex.re_sum, conj_mul_self_eq_normSq, Complex.ofReal_re]
      rw [hsum] at htr0
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)).mp htr0 j (Finset.mem_univ j)
      have hl0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun l _ => Complex.normSq_nonneg _)).mp hk0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp hl0
    let α : ℝ := (Matrix.trace (Aᴴ * A)).re / (Matrix.trace (p (rep r))).re
    have hα_pos : 0 < α := div_pos htr_A_pos htr_p_pos
    have hc_eq_α : Matrix.trace (Aᴴ * A) / Matrix.trace (p (rep r)) = (α : ℂ) := by
      have h1 : Matrix.trace (Aᴴ * A) = ((Matrix.trace (Aᴴ * A)).re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [isHermitian_trace_im_zero (isPSD_conjTranspose_mul A).1]
      have h2 : Matrix.trace (p (rep r)) = ((Matrix.trace (p (rep r))).re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [isHermitian_trace_im_zero (hp_min (rep r)).1.2.1]
      rw [h1, h2, ← Complex.ofReal_div]
    rw [hc_eq_α] at hcorner
    let vr : Matrix (Fin N) (Fin N) ℂ := (((Real.sqrt α)⁻¹ : ℝ) : ℂ) • A
    have hvr_mem : vr ∈ 𝒜 := h𝒜.smul_mem _ hA_mem
    have hp_vr : p r * vr = vr := by
      dsimp [vr, A]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hp_min r).1.2.2]
    have hvr_p : vr * p (rep r) = vr := by
      dsimp [vr, A]
      rw [Matrix.smul_mul, Matrix.mul_assoc, (hp_min (rep r)).1.2.2]
    have hvrH_vr : vrᴴ * vr = p (rep r) := by
      have hconj_s : vrᴴ = (((Real.sqrt α)⁻¹ : ℝ) : ℂ) • Aᴴ := by
        ext i j; simp [vr, conjTranspose_apply]
      rw [hconj_s]
      change ((((Real.sqrt α)⁻¹ : ℝ) : ℂ) • Aᴴ) * ((((Real.sqrt α)⁻¹ : ℝ) : ℂ) • A) = p (rep r)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcorner, smul_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hα_pos),
        inv_mul_cancel₀ (ne_of_gt hα_pos), Complex.ofReal_one, one_smul]
    have hvr_vrH : vr * vrᴴ = p r := by
      let q := vr * vrᴴ
      have hq_proj : IsProjIn 𝒜 q := by
        refine ⟨h𝒜.mul_mem hvr_mem (h𝒜.star_mem hvr_mem), (isPSD_mul_conjTranspose vr).1, ?_⟩
        dsimp [q]
        calc
          (vr * vrᴴ) * (vr * vrᴴ) = vr * (vrᴴ * vr) * vrᴴ := by simp [Matrix.mul_assoc]
          _ = vr * p (rep r) * vrᴴ := by rw [hvrH_vr]
          _ = vr * vrᴴ := by rw [hvr_p]
      have hq_ne : q ≠ 0 := by
        intro h0
        have htr : Matrix.trace q = Matrix.trace (p (rep r)) := by
          dsimp [q]; rw [Matrix.trace_mul_comm vr vrᴴ, hvrH_vr]
        rw [h0, trace_zero] at htr
        rw [← htr, Complex.zero_re] at htr_p_pos
        linarith
      have hpq : p r * q = q := by
        dsimp [q]; rw [← Matrix.mul_assoc, hp_vr]
      exact (hp_min r).2.2 q hq_proj hq_ne hpq
    exact ⟨vr, hvr_mem, hp_vr, hvr_p, hvrH_vr, hvr_vrH⟩
  choose v hv_mem hp_v hv_p hvH_v hv_vH using hex_v
  -- Multiplicity `k c = orthProjRank (p c) ≥ 1`
  let k : Fin m → ℝ := fun c => (orthProjRank (p c) (hp_min c).1.2 : ℝ)
  have hk_pos : ∀ c : Fin m, 0 < k c := fun c =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz =>
      (hp_min c).2.1 ((hp_min c).1.2.rank_eq_zero_iff.mp hz))
  have hk_ge_one : ∀ c : Fin m, 1 ≤ k c := fun c => by
    have hpos : 1 ≤ orthProjRank (p c) (hp_min c).1.2 :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz =>
        (hp_min c).2.1 ((hp_min c).1.2.rank_eq_zero_iff.mp hz))
    dsimp [k]
    exact_mod_cast hpos
  have htr_p_eq_k : ∀ c : Fin m, Matrix.trace (p c) = (k c : ℂ) :=
    fun c => (hp_min c).1.2.trace_eq_rank
  -- Column vectors `u c t = p c *ᵥ single t 1` satisfying `∑ t, outerMat (u c t) (u c t) = p c`
  let u : Fin m → Fin N → (Fin N → ℂ) := fun c t => p c *ᵥ Pi.single t 1
  have hu_sum : ∀ c : Fin m, (∑ t : Fin N, outerMat (u c t) (u c t)) = p c := by
    intro c
    ext i j
    simp only [Matrix.sum_apply, outerMat, Matrix.of_apply, u, mulVec, dotProduct]
    have hcol : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) (t : Fin N),
        (∑ x : Fin N, M a x * (Pi.single t 1 : Fin N → ℂ) x) = M a t := by
      intro M a t
      rw [Finset.sum_eq_single t]
      · simp
      · intro x _ hxt; simp [Pi.single_eq_of_ne hxt]
      · intro ht; exact False.elim (ht (Finset.mem_univ t))
    simp_rw [hcol]
    change (p c * (p c)ᴴ) i j = p c i j
    rw [(hp_min c).1.2.1.eq, (hp_min c).1.2.2]
  -- Kraus operators `K (c, t) : Matrix (Fin m) (Fin N) ℂ` for compression `𝒞 : CPTPMap N m`
  let K_pair : Fin m → Fin N → Matrix (Fin m) (Fin N) ℂ := fun c t =>
    ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
      outerMat (Pi.single r 1) (v r *ᵥ u c t)
  have hK_tp : ∑ c : Fin m, ∑ t : Fin N, (K_pair c t)ᴴ * (K_pair c t) = 1 := by
    have hct : ∀ (c : Fin m) (t : Fin N),
        (K_pair c t)ᴴ * (K_pair c t) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
            v r * outerMat (u c t) (u c t) * (v r)ᴴ := by
      intro c t
      dsimp [K_pair]
      rw [conjTranspose_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single r]
      · rw [outerMat_conjTranspose, outerMat_mul_outerMat]
        have hin : innerVec (Pi.single r (1 : ℂ)) (Pi.single r 1) = 1 := by
          rw [innerVec_self]; simp [normSqVec, Finset.sum_eq_single r]
        rw [hin, one_smul]
        ext i j
        simp only [outerMat, Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply,
          conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro s _ hsr
        rw [outerMat_conjTranspose, outerMat_mul_outerMat]
        have hin : innerVec (Pi.single r (1 : ℂ)) (Pi.single s 1) = 0 := by
          simp only [innerVec, dotProduct, Pi.star_apply]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hxr : x = r
          · subst hxr; simp [Pi.single_eq_of_ne (Ne.symm hsr)]
          · simp [Pi.single_eq_of_ne hxr]
        rw [hin, zero_smul]
      · intro hnot; exact False.elim (hnot hr)
    simp_rw [hct]
    have hsum_t : ∀ c : Fin m,
        (∑ t : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
          v r * outerMat (u c t) (u c t) * (v r)ᴴ) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c), p r := by
      intro c
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : rep r = c := (Finset.mem_filter.mp hr).2
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hu_sum c, ← hrc, hv_p r, hv_vH r]
    simp_rw [hsum_t]
    -- Partition of `Fin m` by fibers `rep r = c`
    rw [← Finset.sum_biUnion]
    · have hbu : Finset.univ.biUnion (fun c : Fin m =>
          Finset.univ.filter (fun r : Fin m => rep r = c)) = Finset.univ := by
        ext r
        simp
      rw [hbu, hp_sum]
    · intro c₁ _ c₂ _ hne s hs₁ hs₂ x hx
      have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
      exact False.elim (hne (h1.symm.trans h2))
  let compress : CPTPMap N m :=
    { r := m * N
      K := fun q => K_pair (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
      trace_preserving := by
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        exact hK_tp }
  -- Kraus operators `L (c, t) = (1 / √(k c)) • (K_pair c t)ᴴ` for recovery `ℛ : CPTPMap m N`
  let L_pair : Fin m → Fin N → Matrix (Fin N) (Fin m) ℂ := fun c t =>
    (((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • (K_pair c t)ᴴ
  have hL_tp : ∑ c : Fin m, ∑ t : Fin N, (L_pair c t)ᴴ * (L_pair c t) = 1 := by
    have hconj_L : ∀ c t, (L_pair c t)ᴴ = (((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • (K_pair c t) := by
      intro c t; ext i j; simp [L_pair, conjTranspose_apply]
    simp_rw [hconj_L]
    have hsum_t : ∀ c : Fin m,
        (∑ t : Fin N, (((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • K_pair c t * L_pair c t) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
          outerMat (Pi.single r 1) (Pi.single r 1) := by
      intro c
      have hterm : ∀ t : Fin N,
          (((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • K_pair c t * L_pair c t =
          (((k c)⁻¹ : ℝ) : ℂ) • ((K_pair c t) * (K_pair c t)ᴴ) := by
        intro t
        change ((((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • K_pair c t) *
            ((((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • (K_pair c t)ᴴ) = _
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (le_of_lt (hk_pos c))]
      simp_rw [hterm, ← Finset.smul_sum]
      have hKKH : (∑ t : Fin N, (K_pair c t) * (K_pair c t)ᴴ) =
          (k c : ℂ) • ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
            outerMat (Pi.single r 1) (Pi.single r 1) := by
        have hexp_t : ∀ t : Fin N,
            (K_pair c t) * (K_pair c t)ᴴ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
              ∑ s ∈ Finset.univ.filter (fun s : Fin m => rep s = c),
                (innerVec (v r *ᵥ u c t) (v s *ᵥ u c t)) •
                  outerMat (Pi.single r 1) (Pi.single s 1) := by
          intro t
          dsimp [K_pair]
          rw [conjTranspose_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [outerMat_conjTranspose, outerMat_mul_outerMat]
        simp_rw [hexp_t]
        rw [Finset.sum_comm]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r]
        · rw [← Finset.sum_smul]
          congr 1
          have hrc : rep r = c := (Finset.mem_filter.mp hr).2
          have htr_eq : (∑ t : Fin N, innerVec (v r *ᵥ u c t) (v r *ᵥ u c t)) =
              Matrix.trace ((v r)ᴴ * v r * (∑ t : Fin N, outerMat (u c t) (u c t))) := by
            rw [Matrix.mul_sum, trace_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hin_eq : innerVec (v r *ᵥ u c t) (v r *ᵥ u c t) =
                innerVec (u c t) (((v r)ᴴ * v r) *ᵥ u c t) := by
              have h := innerVec_mulVec ((v r)ᴴ) (u c t) (v r *ᵥ u c t)
              rw [conjTranspose_conjTranspose, mulVec_mulVec] at h
              exact h.symm
            rw [hin_eq, ← trace_outerMat]
            have hmul_out : ((v r)ᴴ * v r) * outerMat (u c t) (u c t) =
                outerMat (((v r)ᴴ * v r) *ᵥ u c t) (u c t) := by
              ext i j
              simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, mulVec, dotProduct,
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by ring
            rw [hmul_out]
          rw [htr_eq, hu_sum c, hvH_v r, hrc, (hp_min c).1.2.2, htr_p_eq_k c]
        · intro s hs hsr
          rw [← Finset.sum_smul]
          have hzero : (∑ t : Fin N, innerVec (v r *ᵥ u c t) (v s *ᵥ u c t)) = 0 := by
            have hvsr : (v s)ᴴ * v r = 0 := by
              calc
                (v s)ᴴ * v r = (p s * v s)ᴴ * (p r * v r) := by rw [hp_v s, hp_v r]
                _ = (v s)ᴴ * (p s * p r) * v r := by
                      rw [conjTranspose_mul, (hp_min s).1.2.1.eq]; simp [Matrix.mul_assoc]
                _ = 0 := by simp [hp_mul s r, hsr]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [innerVec_mulVec, mulVec_mulVec, hvsr, zero_mulVec]
            simp [innerVec]
          rw [hzero, zero_smul]
        · intro hnot; exact False.elim (hnot hr)
      rw [hKKH, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (hk_pos c)),
        Complex.ofReal_one, one_smul]
    simp_rw [hsum_t]
    rw [← Finset.sum_biUnion]
    · have hbu : Finset.univ.biUnion (fun c : Fin m =>
          Finset.univ.filter (fun r : Fin m => rep r = c)) = Finset.univ := by
        ext r; simp
      rw [hbu]
      ext i j
      simp only [Matrix.sum_apply, outerMat, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
        · simp
        · intro r _ hri; simp [Pi.single_eq_of_ne (Ne.symm hri)]
        · intro hi0; exact False.elim (hi0 (Finset.mem_univ i))
      · rw [Matrix.one_apply_ne hij]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hir : i = r
        · subst hir; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · simp [Pi.single_eq_of_ne hir]
    · intro c₁ _ c₂ _ hne s hs₁ hs₂ x hx
      have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
      exact False.elim (hne (h1.symm.trans h2))
  let recover : CPTPMap m N :=
    { r := m * N
      K := fun q => L_pair (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
      trace_preserving := by
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        exact hL_tp }
  -- Explicit entry formula for `compress.apply M`
  have hcompress_entry : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (r s : Fin m),
      (compress.apply M) r s =
        if rep r = rep s then Matrix.trace ((v r)ᴴ * M * v s) else 0 := by
    intro M r s
    unfold CPTPMap.apply
    rw [Matrix.sum_apply]
    dsimp [compress]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hK_row : ∀ (c : Fin m) (t : Fin N) (a : Fin m) (x : Fin N),
        K_pair c t a x = if rep a = c then star ((v a *ᵥ u c t) x) else 0 := by
      intro c t a x
      simp only [K_pair, Matrix.sum_apply, outerMat, Matrix.of_apply]
      by_cases hac : rep a = c
      · simp only [hac, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hac⟩))
      · simp only [hac, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hba : a ≠ b := fun h => hac (h ▸ (Finset.mem_filter.mp hb).2)
        simp [Pi.single_eq_of_ne hba]
    by_cases hrs : rep r = rep s
    · simp only [hrs, ↓reduceIte]
      rw [Finset.sum_eq_single (rep s)]
      · let c := rep s
        have hrc : rep r = c := hrs
        have hsc : rep s = c := rfl
        have ht_term : ∀ t : Fin N,
            (K_pair c t * M * (K_pair c t)ᴴ) r s =
              innerVec (v r *ᵥ u c t) (M *ᵥ (v s *ᵥ u c t)) := by
          intro t
          have hKr : ∀ y, K_pair c t r y = star ((v r *ᵥ u c t) y) :=
            fun y => by simp [hK_row, hrc]
          have hKs : ∀ x, K_pair c t s x = star ((v s *ᵥ u c t) x) :=
            fun x => by simp [hK_row, hsc]
          let w₁ := v r *ᵥ u c t
          let w₂ := v s *ᵥ u c t
          change (K_pair c t * M * (K_pair c t)ᴴ) r s = innerVec w₁ (M *ᵥ w₂)
          simp only [Matrix.mul_apply, conjTranspose_apply, hKr, hKs, star_star, Finset.sum_mul]
          change (∑ x : Fin N, ∑ y : Fin N, star (w₁ y) * M y x * w₂ x) = innerVec w₁ (M *ᵥ w₂)
          simp only [innerVec, mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
        rw [Finset.sum_congr rfl (fun t _ => ht_term t)]
        have htr_sum : (∑ t : Fin N, innerVec (v r *ᵥ u c t) (M *ᵥ (v s *ᵥ u c t))) =
            Matrix.trace (((v r)ᴴ * M * v s) * (∑ t : Fin N, outerMat (u c t) (u c t))) := by
          rw [Matrix.mul_sum, trace_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hin_eq : innerVec (v r *ᵥ u c t) (M *ᵥ (v s *ᵥ u c t)) =
              innerVec (u c t) (((v r)ᴴ * M * v s) *ᵥ u c t) := by
            have h := innerVec_mulVec ((v r)ᴴ) (u c t) (M *ᵥ (v s *ᵥ u c t))
            rw [conjTranspose_conjTranspose] at h
            have hvec : (v r)ᴴ *ᵥ (M *ᵥ (v s *ᵥ u c t)) = ((v r)ᴴ * M * v s) *ᵥ u c t := by
              simp [mulVec_mulVec, Matrix.mul_assoc]
            rw [hvec] at h
            exact h.symm
          rw [hin_eq, ← trace_outerMat]
          congr 1; ext i j
          simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, mulVec, dotProduct,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun _ _ => by ring
        rw [htr_sum, hu_sum c]
        dsimp [c]
        rw [Matrix.mul_assoc, hv_p s]
      · intro c _ hcs
        refine Finset.sum_eq_zero fun t _ => ?_
        have hrc_ne : rep r ≠ c := by rw [hrs]; exact Ne.symm hcs
        simp [Matrix.mul_apply, hK_row, hrc_ne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · simp only [hrs, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ => ?_
      by_cases hrc : rep r = c
      · have hsc : rep s ≠ c := fun h => hrs (hrc.trans h.symm)
        simp [Matrix.mul_apply, conjTranspose_apply, hK_row, hsc]
      · simp [Matrix.mul_apply, hK_row, hrc]
  -- Key corner identity for `M ∈ 𝒜` when `rep r = rep s`:
  -- `(v r)ᴴ * M * v s = (((compress.apply M) r s) / k (rep r)) • p (rep r)`
  -- and `p r * M * p s = (((compress.apply M) r s) / k (rep r)) • (v r * (v s)ᴴ)`!
  have hblock_corner : ∀ {M : Matrix (Fin N) (Fin N) ℂ}, M ∈ 𝒜 → ∀ r s : Fin m,
      rep r = rep s →
      (v r)ᴴ * M * v s = (((compress.apply M) r s) / (k (rep r) : ℂ)) • p (rep r) ∧
      p r * M * p s = (((compress.apply M) r s) / (k (rep r) : ℂ)) • (v r * (v s)ᴴ) := by
    intro M hM r s hrs
    let c := rep r
    have hvrMvs_mem : (v r)ᴴ * M * v s ∈ 𝒜 :=
      h𝒜.mul_mem (h𝒜.mul_mem (h𝒜.star_mem (hv_mem r)) hM) (hv_mem s)
    have hpc_L : p c * ((v r)ᴴ * M * v s) = (v r)ᴴ * M * v s := by
      have hpvrH : p c * (v r)ᴴ = (v r)ᴴ := by
        have h := congrArg Matrix.conjTranspose (hv_p r)
        rw [conjTranspose_mul, (hp_min c).1.2.1.eq] at h
        exact h
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpvrH]
    have hpc_R : ((v r)ᴴ * M * v s) * p c = (v r)ᴴ * M * v s := by
      rw [Matrix.mul_assoc]; dsimp [c]; rw [hrs, hv_p s]
    have hcor := minProj_corner_eq_smul h𝒜 (hp_min c) hvrMvs_mem
    rw [hpc_L, hpc_R, htr_p_eq_k c] at hcor
    have hent := hcompress_entry M r s
    simp only [hrs, ↓reduceIte] at hent
    rw [← hent] at hcor
    refine ⟨hcor, ?_⟩
    calc
      p r * M * p s = (v r * (v r)ᴴ) * M * (v s * (v s)ᴴ) := by rw [hv_vH r, hv_vH s]
      _ = v r * ((v r)ᴴ * M * v s) * (v s)ᴴ := by simp [Matrix.mul_assoc]
      _ = (((compress.apply M) r s) / (k c : ℂ)) • (v r * p c * (v s)ᴴ) := by
            rw [hcor, mul_smul_comm, smul_mul_assoc]
      _ = (((compress.apply M) r s) / (k c : ℂ)) • (v r * (v s)ᴴ) := by
            dsimp [c]; rw [hv_p r]
  -- If `rep r ≠ rep s`, `p r * M * p s = 0` for all `M ∈ 𝒜`!
  have hblock_zero : ∀ {M : Matrix (Fin N) (Fin N) ℂ}, M ∈ 𝒜 → ∀ r s : Fin m,
      rep r ≠ rep s → p r * M * p s = 0 := by
    intro M hM r s hne
    by_contra hnz
    exact hne ((hrep_eq_iff r s).mpr ⟨M, hM, hnz⟩)
  -- 1. Lossless round-trip `recover (compress M) = M` for all `M ∈ 𝒜`
  have hround_trip : ∀ M ∈ 𝒜, recover.apply (compress.apply M) = M := by
    intro M hM
    let X := compress.apply M
    change (∑ q : Fin (m * N), L_pair (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 *
        X * (L_pair (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)ᴴ) = M
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hc_sum : ∀ c : Fin m,
        (∑ t : Fin N, L_pair c t * X * (L_pair c t)ᴴ) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
          ∑ s ∈ Finset.univ.filter (fun s : Fin m => rep s = c),
            p r * M * p s := by
      intro c
      have hconj_L : ∀ t, (L_pair c t)ᴴ = (((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • (K_pair c t) := by
        intro t; ext i j; simp [L_pair, conjTranspose_apply]
      have ht_eq : ∀ t : Fin N,
          L_pair c t * X * (L_pair c t)ᴴ =
          (((k c)⁻¹ : ℝ) : ℂ) • ((K_pair c t)ᴴ * X * (K_pair c t)) := by
        intro t
        rw [hconj_L t]
        change ((((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • (K_pair c t)ᴴ) * X *
            ((((Real.sqrt (k c))⁻¹ : ℝ) : ℂ) • K_pair c t) = _
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          ← mul_inv, Real.mul_self_sqrt (le_of_lt (hk_pos c))]
      simp_rw [ht_eq, ← Finset.smul_sum]
      have hKXK : ∀ t : Fin N,
          (K_pair c t)ᴴ * X * (K_pair c t) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
            ∑ s ∈ Finset.univ.filter (fun s : Fin m => rep s = c),
              X r s • (v r * outerMat (u c t) (u c t) * (v s)ᴴ) := by
        intro t
        dsimp [K_pair]
        rw [conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [outerMat_conjTranspose]
        have hout_conj : v r * outerMat (u c t) (u c t) * (v s)ᴴ =
            outerMat (v r *ᵥ u c t) (v s *ᵥ u c t) := by
          ext i j
          simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, conjTranspose_apply,
            mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hout_conj]
        ext i j
        simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single r]
          · simp only [Pi.single_eq_same, star_one]
            ring
          · intro a _ har
            simp [har]
          · intro hr0; exact False.elim (hr0 (Finset.mem_univ r))
        · intro b _ hbs
          simp [hbs]
        · intro hs0; exact False.elim (hs0 (Finset.mem_univ s))
      simp_rw [hKXK]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hrc : rep r = c := (Finset.mem_filter.mp hr).2
      have hsc : rep s = c := (Finset.mem_filter.mp hs).2
      have hrs : rep r = rep s := hrc.trans hsc.symm
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hu_sum c,
        ← hrc, hv_p r, smul_smul]
      have hbc := (hblock_corner hM r s hrs).2
      rw [hbc]
      congr 1
      dsimp [X]
      rw [Complex.ofReal_inv, div_eq_inv_mul]
    simp_rw [hc_sum]
    have hdecomp : M = (∑ r : Fin m, p r) * M * (∑ s : Fin m, p s) := by
      rw [hp_sum, Matrix.one_mul, Matrix.mul_one]
    conv_rhs => rw [hdecomp, Matrix.sum_mul, Matrix.sum_mul]
    have hrhs_expand : (∑ r : Fin m, p r * M * ∑ s : Fin m, p s) =
        ∑ r : Fin m, ∑ s : Fin m, p r * M * p s :=
      Finset.sum_congr rfl fun r _ => Matrix.mul_sum _ _ _
    rw [hrhs_expand]
    -- Reindex `∑ r, ∑ s` by `c = rep r` (since `rep r ≠ rep s → p r * M * p s = 0`)
    have hpart_r : (∑ r : Fin m, ∑ s : Fin m, p r * M * p s) =
        ∑ c : Fin m, ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
          ∑ s : Fin m, p r * M * p s := by
      rw [← Finset.sum_biUnion]
      · have hbu : Finset.univ.biUnion (fun c : Fin m =>
            Finset.univ.filter (fun r : Fin m => rep r = c)) = Finset.univ := by
          ext r; simp
        rw [hbu]
      · intro c₁ _ c₂ _ hne s hs₁ hs₂ x hx
        exact False.elim (hne ((Finset.mem_filter.mp (hs₁ hx)).2.symm.trans
          (Finset.mem_filter.mp (hs₂ hx)).2))
    rw [hpart_r]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r hr => ?_
    have hrc : rep r = c := (Finset.mem_filter.mp hr).2
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not => ?_
    have hsc : rep s ≠ c := fun h => hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    exact hblock_zero hM r s (fun hrs => hsc (hrs.symm.trans hrc))
  -- 2. Unital `*-`homomorphism `φ(M) = diag(1 / k(rep r)) * compress.apply M`
  let Dk : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun r => (k (rep r) : ℂ))
  let Dk_inv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun r => (((k (rep r))⁻¹ : ℝ) : ℂ))
  let φ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun M => Dk_inv * compress.apply M
  have hDk_comm : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      ∀ f : Fin m → ℂ, (∀ r s, rep r = rep s → f r = f s) →
        Matrix.diagonal f * compress.apply M = compress.apply M * Matrix.diagonal f := by
    intro M f hf
    ext r s
    simp only [diagonal_mul, mul_diagonal, hcompress_entry]
    by_cases hrs : rep r = rep s
    · simp only [hrs, ↓reduceIte, hf r s hrs, mul_comm]
    · simp [hrs]
  have hφ_entry : ∀ M (r s : Fin m),
      φ M r s = (((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply M) r s := by
    intro M r s; simp [φ, Dk_inv]
  have hcompress_eq_Dk_φ : ∀ M, compress.apply M = Dk * φ M := by
    intro M
    dsimp [φ, Dk, Dk_inv]
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have hd1 : Matrix.diagonal (fun r : Fin m =>
        (k (rep r) : ℂ) * (((k (rep r))⁻¹ : ℝ) : ℂ)) = 1 := by
      ext r s
      by_cases hrs : r = s
      · subst hrs
        rw [diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt (hk_pos (rep r))), Complex.ofReal_one]
      · simp [diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]
    rw [hd1, Matrix.one_mul]
  have hφ_one : φ 1 = 1 := by
    ext r s
    rw [hφ_entry, hcompress_entry]
    by_cases hrs : rep r = rep s
    · simp only [hrs, ↓reduceIte, Matrix.mul_one]
      by_cases h_eq : r = s
      · subst h_eq
        rw [hvH_v r, htr_p_eq_k (rep r), Matrix.one_apply_eq, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt (hk_pos (rep r))), Complex.ofReal_one]
      · have hv0 : (v r)ᴴ * v s = 0 := by
          calc
            (v r)ᴴ * v s = (p r * v r)ᴴ * (p s * v s) := by rw [hp_v r, hp_v s]
            _ = (v r)ᴴ * (p r * p s) * v s := by
                  rw [conjTranspose_mul, (hp_min r).1.2.1.eq]; simp [Matrix.mul_assoc]
            _ = 0 := by simp [hp_mul r s, h_eq]
        rw [hv0, trace_zero, mul_zero, Matrix.one_apply_ne h_eq]
    · have hne : r ≠ s := fun h => hrs (h ▸ rfl)
      simp [hrs, Matrix.one_apply_ne hne]
  have hφ_add : ∀ X Y, φ (X + Y) = φ X + φ Y := by
    intro X Y; dsimp [φ]; rw [compress.apply_add, Matrix.mul_add]
  have hφ_sub : ∀ X Y, φ (X - Y) = φ X - φ Y := by
    intro X Y; dsimp [φ]; rw [compress.apply_sub, Matrix.mul_sub]
  have hφ_smul : ∀ (c : ℂ) X, φ (c • X) = c • φ X := by
    intro c X; dsimp [φ]; rw [compress.apply_smul, Matrix.mul_smul]
  have hφ_star : ∀ X, φ (Xᴴ) = (φ X)ᴴ := by
    intro X
    ext r s
    rw [conjTranspose_apply, hφ_entry, hφ_entry, hcompress_entry, hcompress_entry]
    by_cases hrs : rep r = rep s
    · simp only [hrs, ↓reduceIte, star_mul']
      have hsc : star (((k (rep s))⁻¹ : ℝ) : ℂ) = (((k (rep s))⁻¹ : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal]
      rw [hsc]
      congr 1
      have htr : star (Matrix.trace ((v s)ᴴ * X * v r)) =
          Matrix.trace (((v s)ᴴ * X * v r)ᴴ) := by
        simp [Matrix.trace, Matrix.diag, conjTranspose_apply]
      rw [htr, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp [Matrix.mul_assoc]
    · have hsr : rep s ≠ rep r := fun h => hrs h.symm
      simp [hrs, hsr]
  have hφ_mul : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → φ (X * Y) = φ X * φ Y := by
    intro X Y hX hY
    ext r s
    rw [hφ_entry, Matrix.mul_apply]
    simp_rw [hφ_entry]
    rw [hcompress_entry]
    by_cases hrs : rep r = rep s
    · have hite : (if rep r = rep s then Matrix.trace ((v r)ᴴ * (X * Y) * v s) else 0) =
          Matrix.trace ((v r)ᴴ * (X * Y) * v s) := by simp [hrs]
      rw [hite]
      -- Restrict sum over `q : Fin m` to `rep q = rep r`
      have hsum_q : (∑ q : Fin m,
          (((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply X) r q *
            ((((k (rep q))⁻¹ : ℝ) : ℂ) * (compress.apply Y) q s)) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = rep r),
            (((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply X) r q *
              ((((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply Y) q s) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [(Finset.mem_filter.mp hq).2]
        · intro q _ hq_not
          have hqr : rep r ≠ rep q := fun h =>
            hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.symm⟩)
          simp [hcompress_entry X r q, hqr]
      rw [hsum_q]
      -- Use `(v q) * (((compress.apply Y) q s / k (rep r)) • p (rep r)) = p q * Y * v s`
      have hterm_q : ∀ q ∈ Finset.univ.filter (fun q : Fin m => rep q = rep r),
          (((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply X) r q *
            ((((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply Y) q s) =
          (((k (rep r))⁻¹ : ℝ) : ℂ) * Matrix.trace ((v r)ᴴ * X * p q * Y * v s) := by
        intro q hq
        have hqr : rep q = rep r := (Finset.mem_filter.mp hq).2
        have hqs : rep q = rep s := hqr.trans hrs
        have hcorY := (hblock_corner hY q s hqs).1
        rw [hqr] at hcorY
        have h1 : (compress.apply X) r q = Matrix.trace ((v r)ᴴ * X * v q) := by
          have hrq : rep r = rep q := hqr.symm
          simp [hcompress_entry X r q, hrq]
        rw [h1]
        have h2 : Matrix.trace ((v r)ᴴ * X * v q) *
            ((((k (rep r))⁻¹ : ℝ) : ℂ) * (compress.apply Y) q s) =
            Matrix.trace ((v r)ᴴ * X * v q *
              ((((compress.apply Y) q s) / (k (rep r) : ℂ)) • p (rep r))) := by
          have hvq_p : v q * p (rep r) = v q := by rw [← hqr, hv_p q]
          rw [Matrix.mul_smul, Matrix.mul_assoc ((v r)ᴴ * X) (v q) (p (rep r)),
            hvq_p, trace_smul, smul_eq_mul, mul_comm, Complex.ofReal_inv, div_eq_inv_mul]
        have h3 : (v r)ᴴ * X * v q *
            ((((compress.apply Y) q s) / (k (rep r) : ℂ)) • p (rep r)) =
            (v r)ᴴ * X * p q * Y * v s := by
          rw [← hcorY]
          calc
            (v r)ᴴ * X * v q * ((v q)ᴴ * Y * v s)
                = (v r)ᴴ * X * (v q * (v q)ᴴ) * Y * v s := by simp [Matrix.mul_assoc]
            _ = (v r)ᴴ * X * p q * Y * v s := by rw [hv_vH q]
        rw [mul_assoc, h2, h3]
      rw [Finset.sum_congr rfl hterm_q, ← Finset.mul_sum, ← trace_sum]
      congr 1
      -- For `rep q ≠ rep r`, `(v r)ᴴ * X * p q = ((v r)ᴴ * p r * X * p q) = 0`!
      have hfull : (∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = rep r),
          (v r)ᴴ * X * p q * Y * v s) =
          ∑ q : Fin m, (v r)ᴴ * X * p q * Y * v s := by
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
        have hrq : rep r ≠ rep q := fun h =>
          hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.symm⟩)
        have hvrH : (v r)ᴴ = (v r)ᴴ * p r := by
          have h := congrArg Matrix.conjTranspose (hp_v r)
          rw [conjTranspose_mul, (hp_min r).1.2.1.eq] at h; exact h.symm
        calc
          (v r)ᴴ * X * p q * Y * v s
              = (v r)ᴴ * (p r * X * p q) * Y * v s := by
                  conv_lhs => rw [hvrH]
                  simp [Matrix.mul_assoc]
          _ = 0 := by rw [hblock_zero hX r q hrq]; simp
      rw [hfull, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, hp_sum, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    · simp only [hrs, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hrq : rep r = rep q
      · have hqs : rep q ≠ rep s := fun h => hrs (hrq.trans h)
        simp [hcompress_entry Y q s, hqs]
      · simp [hcompress_entry X r q, hrq]
  -- Trace identity: `Tr(Dk * φ M) = Tr(compress.apply M) = Tr M`!
  have htr_Dk_φ : ∀ M, Matrix.trace (Dk * φ M) = Matrix.trace M := by
    intro M
    rw [← hcompress_eq_Dk_φ M, compress.map_trace M]
  -- Lagrange polynomial homomorphism: `φ(lagrangeListMat K_list a X) = lagrangeListMat K_list a (φ X)`
  have hφ_lagrange : ∀ (K_list : List ℝ) (a : ℝ) {X : Matrix (Fin N) (Fin N) ℂ},
      X ∈ 𝒜 → φ (lagrangeListMat K_list a X) = lagrangeListMat K_list a (φ X) := by
    intro K_list a X hX
    induction K_list with
    | nil =>
      simp only [lagrangeListMat, List.map_nil, List.prod_nil]
      exact hφ_one
    | cons b tl ih =>
      have hL1 : lagrangeListMat (b :: tl) a X =
          (((a - b : ℝ)⁻¹ : ℂ) • (X - (b : ℂ) • 1)) * lagrangeListMat tl a X := rfl
      have hL2 : lagrangeListMat (b :: tl) a (φ X) =
          (((a - b : ℝ)⁻¹ : ℂ) • (φ X - (b : ℂ) • 1)) * lagrangeListMat tl a (φ X) := rfl
      rw [hL1, hL2]
      have hm1 : (((a - b : ℝ)⁻¹ : ℂ) • (X - (b : ℂ) • 1)) ∈ 𝒜 :=
        h𝒜.smul_mem _ (h𝒜.sub_mem hX (h𝒜.smul_mem _ h𝒜.one_mem))
      have hm2 : lagrangeListMat tl a X ∈ 𝒜 := h𝒜.lagrangeListMat_mem tl a hX
      rw [hφ_mul hm1 hm2, ih, hφ_smul, hφ_sub, hφ_smul, hφ_one]
  -- Spectral functional calculus through `φ` and `compress.apply`!
  have hφ_spectral_fun : ∀ {H : Matrix (Fin N) (Fin N) ℂ}, H ∈ 𝒜 →
      ∀ (hH : H.IsHermitian) (f : ℝ → ℝ),
        let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
        φ (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) =
          let hφH : (φ H).IsHermitian := by rw [IsHermitian, ← hφ_star, hH.eq]
          let V : Matrix (Fin m) (Fin m) ℂ := hφH.eigenvectorUnitary
          V * Matrix.diagonal (fun r => (f (hφH.eigenvalues r) : ℂ)) * Vᴴ := by
    intro H hH_mem hH f
    let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hH.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.eigenvectorUnitary
    have hspecH : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ :=
      isHermitian_spectral_eq hH
    have hφH : (φ H).IsHermitian := by rw [IsHermitian, ← hφ_star, hH.eq]
    let V : Matrix (Fin m) (Fin m) ℂ := hφH.eigenvectorUnitary
    have hV : Vᴴ * V = 1 := unitary_conjTranspose_mul hφH.eigenvectorUnitary
    have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hφH.eigenvectorUnitary
    have hspecφ : φ H = V * Matrix.diagonal (fun r => (hφH.eigenvalues r : ℂ)) * Vᴴ :=
      isHermitian_spectral_eq hφH
    let S : Finset ℝ := Finset.univ.image hH.eigenvalues ∪ Finset.univ.image hφH.eigenvalues
    let nodeList : ℝ → List ℝ := fun a => (S.erase a).toList
    have hevalN : U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ =
        ∑ a ∈ S, ((f a : ℂ) • lagrangeListMat (nodeList a) a H) := by
      conv_rhs => rw [hspecH]
      have hpull : (∑ a ∈ S, ((f a : ℂ) •
          lagrangeListMat (nodeList a) a
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ))) =
          U * (∑ a ∈ S, Matrix.diagonal
            (fun i => ((f a * lagrangeListReal (nodeList a) a (hH.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [unitary_diag_lagrangeListMat hU hUU hH.eigenvalues (nodeList a) a,
          conj_unitary_diag_smul]
        have hfg : (fun i => (f a : ℂ) * (lagrangeListReal (nodeList a) a (hH.eigenvalues i) : ℂ)) =
            (fun i => ((f a * lagrangeListReal (nodeList a) a (hH.eigenvalues i) : ℝ) : ℂ)) := by
          ext i; push_cast; rfl
        rw [hfg]
      rw [hpull]
      symm; congr 2; ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
        congr 1
        have hmemS : hH.eigenvalues i ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        rw [Finset.sum_eq_single (hH.eigenvalues i)]
        · have hnot : hH.eigenvalues i ∉ nodeList (hH.eigenvalues i) := by
            dsimp [nodeList]; rw [Finset.mem_toList]; exact Finset.notMem_erase _ _
          rw [lagrangeListReal_self _ _ hnot, mul_one]
        · intro a _ hne
          have hm_in : hH.eigenvalues i ∈ nodeList a := by
            dsimp [nodeList]; rw [Finset.mem_toList]
            exact Finset.mem_erase.mpr ⟨hne.symm, hmemS⟩
          rw [lagrangeListReal_eq_zero _ _ _ hm_in, mul_zero]
        · intro hnot; exact False.elim (hnot hmemS)
      · simp [diagonal_apply_ne _ hij]
    have hevalm : V * Matrix.diagonal (fun r => (f (hφH.eigenvalues r) : ℂ)) * Vᴴ =
        ∑ a ∈ S, ((f a : ℂ) • lagrangeListMat (nodeList a) a (φ H)) := by
      conv_rhs => rw [hspecφ]
      have hpull : (∑ a ∈ S, ((f a : ℂ) •
          lagrangeListMat (nodeList a) a
            (V * Matrix.diagonal (fun r => (hφH.eigenvalues r : ℂ)) * Vᴴ))) =
          V * (∑ a ∈ S, Matrix.diagonal
            (fun r => ((f a * lagrangeListReal (nodeList a) a (hφH.eigenvalues r) : ℝ) : ℂ))) * Vᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [unitary_diag_lagrangeListMat hV hVV hφH.eigenvalues (nodeList a) a,
          conj_unitary_diag_smul]
        have hfg : (fun r => (f a : ℂ) * (lagrangeListReal (nodeList a) a (hφH.eigenvalues r) : ℂ)) =
            (fun r => ((f a * lagrangeListReal (nodeList a) a (hφH.eigenvalues r) : ℝ) : ℂ)) := by
          ext r; push_cast; rfl
        rw [hfg]
      rw [hpull]
      symm; congr 2; ext r s
      rw [Matrix.sum_apply]
      by_cases hrs : r = s
      · subst hrs
        simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
        congr 1
        have hmemS : hφH.eigenvalues r ∈ S :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
        rw [Finset.sum_eq_single (hφH.eigenvalues r)]
        · have hnot : hφH.eigenvalues r ∉ nodeList (hφH.eigenvalues r) := by
            dsimp [nodeList]; rw [Finset.mem_toList]; exact Finset.notMem_erase _ _
          rw [lagrangeListReal_self _ _ hnot, mul_one]
        · intro a _ hne
          have hm_in : hφH.eigenvalues r ∈ nodeList a := by
            dsimp [nodeList]; rw [Finset.mem_toList]
            exact Finset.mem_erase.mpr ⟨hne.symm, hmemS⟩
          rw [lagrangeListReal_eq_zero _ _ _ hm_in, mul_zero]
        · intro hnot; exact False.elim (hnot hmemS)
      · simp [diagonal_apply_ne _ hrs]
    change φ (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) =
      V * Matrix.diagonal (fun r => (f (hφH.eigenvalues r) : ℂ)) * Vᴴ
    rw [hevalN, hevalm]
    have hφ_sum : ∀ (T : Finset ℝ),
        φ (∑ a ∈ T, ((f a : ℂ) • lagrangeListMat (nodeList a) a H)) =
          ∑ a ∈ T, ((f a : ℂ) • lagrangeListMat (nodeList a) a (φ H)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have h0 : φ 0 = 0 := by dsimp [φ]; rw [compress.apply_zero, Matrix.mul_zero]
        simpa using h0
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha, hφ_add, ih, hφ_smul, hφ_lagrange (nodeList a) a hH_mem,
          Finset.sum_insert ha]
    exact hφ_sum S
  have hφ_matPosRpow : ∀ {H : Matrix (Fin N) (Fin N) ℂ}, H ∈ 𝒜 → H.IsHermitian →
      ∀ s : ℝ, φ (matPosRpow H s) = matPosRpow (φ H) s := by
    intro H hH_mem hH s
    have hφH : (φ H).IsHermitian := by rw [IsHermitian, ← hφ_star, hH.eq]
    simp only [matPosRpow, hH, hφH, ↓reduceDIte]
    exact hφ_spectral_fun hH_mem hH (fun t => if 0 < t then t ^ s else 0)
  -- Furthermore, `matPosRpow (compress.apply H) s = diag(k(rep r)^s) * matPosRpow (φ H) s`!
  -- Why? Because `Dk_half := diag(k(rep r)^(1/2))` commutes with `compress.apply M` and
  -- `compress.apply H = Dk_half * φ H * Dk_half`? Wait: even simpler!
  -- Since `Dk_pow s := diag(k(rep r)^s)` commutes with EVERY `φ(M)` (since `φ(M) = Dk_inv * compress.apply M`
  -- also vanishes when `rep r ≠ rep s`!), let's prove `matPosRpow (compress.apply H) s = diag(k(rep r)^s) * φ(matPosRpow H s)`
  -- for `IsPSD H` (`H ∈ 𝒜`)!
  -- WAIT: How do we prove `matPosRpow (Dk * φ H) s = Dk^s * matPosRpow (φ H) s` when `Dk` and `φ H` commute?!
  -- EVEN BETTER: check `matPosRpow (compress.apply H) s` by showing `compress.apply H` is in the
  -- commuting algebra? Wait: `V` of `φ H` might mix equal-eigenvalue subspaces across different `k_c`
  -- if two classes have different `k_c` and the same eigenvalue of `φ H`!
  -- GOOD CATCH!! Let's check that! If class `c₁` has `k_{c₁} = 1` and class `c₂` has `k_{c₂} = 2`,
  -- and both have eigenvalue `λ = 1` in `φ H`, an arbitrary eigenvector basis `V` of `φ H` could mix
  -- `c₁` and `c₂`, whereas `compress.apply H` has eigenvalues `1 * 1 = 1` on `c₁` and `2 * 1 = 2` on `c₂`!
  -- HOW DO WE AVOID MIXING DIFFERENT `c` CLASSES IN `V`?!
  -- SUPER EASY!! Split `φ(M) = ∑ c : Fin m, φ_c(M)` where `P_c := diag(1_{rep r = c})` are the
  -- mutually orthogonal central block projections on `Fin m` (`∑_c P_c = I_m`, `P_c * P_{c'} = δ_{c,c'} P_c`,
  -- `P_c * φ(M) = φ(M) * P_c`)!!
  -- On block `c`, `Dk` is a CONSTANT SCALAR `k c • P_c`!!
  -- Let's verify this 10-line block-projection argument:
  let Pc : Fin m → Matrix (Fin m) (Fin m) ℂ := fun c =>
    Matrix.diagonal (fun r => if rep r = c then 1 else 0)
  have hPc_mul : ∀ c₁ c₂ : Fin m, Pc c₁ * Pc c₂ = if c₁ = c₂ then Pc c₁ else 0 := by
    intro c₁ c₂
    dsimp [Pc]
    rw [diagonal_mul_diagonal]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte]
      congr 1; ext r; split_ifs <;> simp
    · simp only [hc, ↓reduceIte]
      ext r s
      by_cases hrs : r = s
      · subst hrs
        rw [diagonal_apply_eq, Matrix.zero_apply]
        by_cases h1 : rep r = c₁
        · simp [h1, hc]
        · simp [h1]
      · simp [diagonal_apply_ne _ hrs]
  have hPc_sum : ∑ c : Fin m, Pc c = 1 := by
    ext r s
    rw [Matrix.sum_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [Pc, diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (rep r)]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · simp [Pc, diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]
  have hPc_comm_compress : ∀ c M, Pc c * compress.apply M = compress.apply M * Pc c :=
    fun c M => hDk_comm M _ (fun r s hrs => by simp [hrs])
  have hPc_comm_φ : ∀ c M, Pc c * φ M = φ M * Pc c := by
    intro c M
    dsimp [φ]
    have hDcomm : Pc c * Dk_inv = Dk_inv * Pc c := by
      dsimp [Pc, Dk_inv]; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext r; ring
    calc
      Pc c * (Dk_inv * compress.apply M)
          = Dk_inv * (Pc c * compress.apply M) := by
              rw [← Matrix.mul_assoc, hDcomm, Matrix.mul_assoc]
      _ = (Dk_inv * compress.apply M) * Pc c := by
              rw [hPc_comm_compress c M, Matrix.mul_assoc]
  -- Moreover, each `Pc c = φ (Z c)` where `Z c = ∑_{rep r = c} p r ∈ 𝒜`!
  let Zc : Fin m → Matrix (Fin N) (Fin N) ℂ := fun c =>
    ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c), p r
  have hZc_mem : ∀ c, Zc c ∈ 𝒜 := fun c =>
    h𝒜.sum_mem _ _ fun r _ => (hp_min r).1.1
  have hφ_Zc : ∀ c, φ (Zc c) = Pc c := by
    intro c
    ext r s
    rw [hφ_entry, hcompress_entry]
    by_cases hrs : rep r = rep s
    · simp only [hrs, ↓reduceIte]
      by_cases h_eq : r = s
      · subst h_eq
        simp only [Pc, diagonal_apply_eq]
        dsimp [Zc]
        rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
        by_cases hrc : rep r = c
        · simp only [hrc, ↓reduceIte]
          rw [Finset.sum_eq_single r]
          · have hvr_pr : (v r)ᴴ * p r * v r = p (rep r) := by
              calc
                (v r)ᴴ * p r * v r = (v r)ᴴ * (p r * v r) := by simp [Matrix.mul_assoc]
                _ = p (rep r) := by rw [hp_v r, hvH_v r]
            rw [hvr_pr, htr_p_eq_k (rep r), hrc, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (ne_of_gt (hk_pos c)), Complex.ofReal_one]
          · intro q _ hqr
            have h0 : (v r)ᴴ * p q = 0 := by
              have hvrH : (v r)ᴴ = (v r)ᴴ * p r := by
                have h := congrArg Matrix.conjTranspose (hp_v r)
                rw [conjTranspose_mul, (hp_min r).1.2.1.eq] at h; exact h.symm
              have hrq_ne : r ≠ q := Ne.symm hqr
              rw [hvrH, Matrix.mul_assoc, hp_mul r q]
              simp [hrq_ne]
            rw [h0, Matrix.zero_mul, trace_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrc⟩))
        · simp only [hrc, ↓reduceIte]
          have hz : (∑ x ∈ Finset.univ.filter (fun x : Fin m => rep x = c),
              Matrix.trace ((v r)ᴴ * p x * v r)) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hqr : r ≠ q := fun h => hrc (h ▸ (Finset.mem_filter.mp hq).2)
            have h0 : (v r)ᴴ * p q = 0 := by
              have hvrH : (v r)ᴴ = (v r)ᴴ * p r := by
                have h := congrArg Matrix.conjTranspose (hp_v r)
                rw [conjTranspose_mul, (hp_min r).1.2.1.eq] at h; exact h.symm
              rw [hvrH, Matrix.mul_assoc, hp_mul r q]
              simp [hqr]
            rw [h0, Matrix.zero_mul, trace_zero]
          rw [hz, mul_zero]
      · simp only [Pc, diagonal_apply_ne _ h_eq]
        dsimp [Zc]
        rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
        have hz : (∑ x ∈ Finset.univ.filter (fun x : Fin m => rep x = c),
            Matrix.trace ((v r)ᴴ * p x * v s)) = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hrq : r = q
          · subst hrq
            have h0 : p r * v s = 0 := by
              rw [← hp_v s, ← Matrix.mul_assoc, hp_mul r s]
              simp [h_eq]
            rw [Matrix.mul_assoc, h0, Matrix.mul_zero, trace_zero]
          · have h0 : (v r)ᴴ * p q = 0 := by
              have hvrH : (v r)ᴴ = (v r)ᴴ * p r := by
                have h := congrArg Matrix.conjTranspose (hp_v r)
                rw [conjTranspose_mul, (hp_min r).1.2.1.eq] at h; exact h.symm
              rw [hvrH, Matrix.mul_assoc, hp_mul r q]
              simp [hrq]
            rw [h0, Matrix.zero_mul, trace_zero]
        rw [hz, mul_zero]
    · have hne : r ≠ s := fun h => hrs (h ▸ rfl)
      simp [hrs, Pc, diagonal_apply_ne _ hne]
  -- Now prove `matPosRpow` scaling & orthogonal block decomposition!
  have hmatPosRpow_smul_pos : ∀ {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
      {α : ℝ} (hα : 0 < α) (s : ℝ),
      matPosRpow ((α : ℂ) • X) s = ((α ^ s : ℝ) : ℂ) • matPosRpow X s := by
    intro d X hX α hα s
    let U : Matrix (Fin d) (Fin d) ℂ := hX.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hX.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hX.eigenvectorUnitary
    have hspec := isHermitian_spectral_eq hX
    have hαX_H : ((α : ℂ) • X).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hX.eq]
    have hdiag_α : (α : ℂ) • X = U * Matrix.diagonal (fun i => ((α * hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec]
      rw [conj_unitary_diag_smul]
      have hfg : (fun i => (α : ℂ) * (hX.eigenvalues i : ℂ)) =
          (fun i => ((α * hX.eigenvalues i : ℝ) : ℂ)) := by ext i; push_cast; rfl
      rw [hfg]
    rw [matPosRpow_eq_of_unitary_diag hαX_H hU hUU _ hdiag_α s,
        matPosRpow_eq_of_unitary_diag hX hU hUU _ hspec s,
        conj_unitary_diag_smul]
    have hfg2 : (fun i : Fin d =>
        ((if 0 < α * hX.eigenvalues i then (α * hX.eigenvalues i) ^ s else 0 : ℝ) : ℂ)) =
        (fun i : Fin d => ((α ^ s : ℝ) : ℂ) *
          ((if 0 < hX.eigenvalues i then (hX.eigenvalues i) ^ s else 0 : ℝ) : ℂ)) := by
      ext i
      by_cases hi : 0 < hX.eigenvalues i
      · have hαi : 0 < α * hX.eigenvalues i := mul_pos hα hi
        simp only [hi, hαi, ↓reduceIte, ← Complex.ofReal_mul,
          Real.mul_rpow (le_of_lt hα) (le_of_lt hi)]
      · have hαi : ¬ 0 < α * hX.eigenvalues i := fun h =>
          hi ((mul_pos_iff_of_pos_left hα).mp h)
        simp [hi, hαi]
    rw [hfg2]
  -- If `{Y_c}` are mutually orthogonal Hermitian matrices (`c₁ ≠ c₂ → Y_{c₁} * Y_{c₂} = 0`),
  -- then `matPosRpow (∑ c, Y c) s = ∑ c, matPosRpow (Y c) s`!
  -- Wait: how to prove `matPosRpow (Y₁ + Y₂) s = matPosRpow Y₁ s + matPosRpow Y₂ s` when `Y₁ * Y₂ = 0`
  -- and `IsPSD Y₁, IsPSD Y₂`?!
  -- EVEN BETTER: by Lagrange polynomial `P_0(t)` WITH `P_0(0) = 0`!!
  -- Look: for `f(t) = if 0 < t then t^s else 0`, `f(0) = 0`!!
  -- Include `0` in `S`, so the `a = 0` term in `∑_{a ∈ S} f(a) • L_a(X)` has `f(0) = 0`!!
  -- Every other term `a ∈ S, a ≠ 0` has `0 ∈ S.erase a`, so `X - 0 • 1 = X` IS ONE OF THE FACTORS
  -- IN `lagrangeListMat`!!
  -- AND IF `Y₁ * Y₂ = 0 = Y₂ * Y₁`, THEN FOR EVERY `k ≥ 1`, `(Y₁ + Y₂)^k = Y₁^k + Y₂^k`!!
  -- Wait: let's check that! For `a ≠ 0` and `0 ∈ L`, does `lagrangeListMat L a (Y₁ + Y₂)` NOT quite equal
  -- `lagrangeListMat L a Y₁ + lagrangeListMat L a Y₂` because factors `(Y₁ + Y₂ - b I)` have `- b I`?!
  -- Wait: `((Y₁ + Y₂) - b₁ I) * (Y₁ + Y₂)` = `(Y₁ - b₁ I) Y₁ + (Y₂ - b₁ I) Y₂` BECAUSE `Y₁ Y₂ = Y₂ Y₁ = 0`!!
  -- **WHOA!! CHECK THAT IDENTITY!!**
  -- Suppose `Y₁ * Y₂ = 0` and `Y₂ * Y₁ = 0`, and `Z₁, Z₂` satisfy `Y₁ * Z₂ = 0`, `Y₂ * Z₁ = 0`,
  -- `Z₁ = Y₁ * W₁`, `Z₂ = Y₂ * W₂`!
  -- Multiply `(Y₁ + Y₂ - b I)` by `(Z₁ + Z₂)`!!
  -- `((Y₁ - b I) + Y₂) * Z₁ = (Y₁ - b I) * Z₁ + Y₂ * Y₁ * W₁ = (Y₁ - b I) * Z₁`!!
  -- `((Y₂ - b I) + Y₁) * Z₂ = (Y₂ - b I) * Z₂ + Y₁ * Y₂ * W₂ = (Y₂ - b I) * Z₂`!!
  -- SO FOR **ANY** LIST `L` CONTAINING `0` (put `0` AT THE END OF `L`: `L' = ((S.erase a).erase 0).toList ++ [0]`!),
  -- `lagrangeListMat (K ++ [0]) a (Y₁ + Y₂) = lagrangeListMat (K ++ [0]) a Y₁ + lagrangeListMat (K ++ [0]) a Y₂`!!
  have hlagrange_orth_add : ∀ {d : ℕ} {Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ}
      (h12 : Y₁ * Y₂ = 0) (h21 : Y₂ * Y₁ = 0) (a : ℝ) (K : List ℝ),
      lagrangeListMat (K ++ [0]) a (Y₁ + Y₂) =
        lagrangeListMat (K ++ [0]) a Y₁ + lagrangeListMat (K ++ [0]) a Y₂ ∧
      (∃ W₁ W₂, lagrangeListMat (K ++ [0]) a Y₁ = Y₁ * W₁ ∧
        lagrangeListMat (K ++ [0]) a Y₂ = Y₂ * W₂) := by
    intro d Y₁ Y₂ h12 h21 a K
    induction K with
    | nil =>
      have h0 : ∀ X : Matrix (Fin d) (Fin d) ℂ,
          lagrangeListMat ([] ++ [0]) a X = (((a - 0 : ℝ)⁻¹ : ℂ) • X) := by
        intro X
        simp [lagrangeListMat]
      rw [h0, h0, h0, smul_add]
      refine ⟨rfl, (((a - 0 : ℝ)⁻¹ : ℂ) • 1), (((a - 0 : ℝ)⁻¹ : ℂ) • 1), ?_, ?_⟩
      · rw [Matrix.mul_smul, Matrix.mul_one]
      · rw [Matrix.mul_smul, Matrix.mul_one]
    | cons b tl ih =>
      rcases ih with ⟨hsum_tl, W₁, W₂, hW₁, hW₂⟩
      have hcons : ∀ X : Matrix (Fin d) (Fin d) ℂ,
          lagrangeListMat ((b :: tl) ++ [0]) a X =
            (((a - b : ℝ)⁻¹ : ℂ) • (X - (b : ℂ) • 1)) * lagrangeListMat (tl ++ [0]) a X :=
        fun _ => rfl
      rw [hcons, hcons, hcons, hsum_tl, Matrix.mul_add]
      have hL1 : (((a - b : ℝ)⁻¹ : ℂ) • (Y₁ + Y₂ - (b : ℂ) • 1)) * lagrangeListMat (tl ++ [0]) a Y₁ =
          (((a - b : ℝ)⁻¹ : ℂ) • (Y₁ - (b : ℂ) • 1)) * lagrangeListMat (tl ++ [0]) a Y₁ := by
        have hsub : Y₁ + Y₂ - (b : ℂ) • 1 = (Y₁ - (b : ℂ) • 1) + Y₂ := by abel
        have hY₂Z₁ : Y₂ * lagrangeListMat (tl ++ [0]) a Y₁ = 0 := by
          rw [hW₁, ← Matrix.mul_assoc, h21, Matrix.zero_mul]
        rw [hsub, smul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
          hY₂Z₁, smul_zero, add_zero]
      have hL2 : (((a - b : ℝ)⁻¹ : ℂ) • (Y₁ + Y₂ - (b : ℂ) • 1)) * lagrangeListMat (tl ++ [0]) a Y₂ =
          (((a - b : ℝ)⁻¹ : ℂ) • (Y₂ - (b : ℂ) • 1)) * lagrangeListMat (tl ++ [0]) a Y₂ := by
        have hsub : Y₁ + Y₂ - (b : ℂ) • 1 = (Y₂ - (b : ℂ) • 1) + Y₁ := by abel
        have hY₁Z₂ : Y₁ * lagrangeListMat (tl ++ [0]) a Y₂ = 0 := by
          rw [hW₂, ← Matrix.mul_assoc, h12, Matrix.zero_mul]
        rw [hsub, smul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
          hY₁Z₂, smul_zero, add_zero]
      rw [hL1, hL2]
      refine ⟨rfl, ?_⟩
      -- Note `(X - b • 1) * (X * W) = X * ((X - b • 1) * W)`!
      refine ⟨(((a - b : ℝ)⁻¹ : ℂ) • ((Y₁ - (b : ℂ) • 1) * W₁)),
              (((a - b : ℝ)⁻¹ : ℂ) • ((Y₂ - (b : ℂ) • 1) * W₂)), ?_, ?_⟩
      · rw [hW₁, Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        simp [Matrix.sub_mul, Matrix.mul_sub]
      · rw [hW₂, Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        simp [Matrix.sub_mul, Matrix.mul_sub]
  have hmatPosRpow_orth_add : ∀ {d : ℕ} {Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ}
      (hY₁ : Y₁.IsHermitian) (hY₂ : Y₂.IsHermitian)
      (h12 : Y₁ * Y₂ = 0) (h21 : Y₂ * Y₁ = 0) (s : ℝ),
      matPosRpow (Y₁ + Y₂) s = matPosRpow Y₁ s + matPosRpow Y₂ s := by
    intro d Y₁ Y₂ hY₁ hY₂ h12 h21 s
    have hY₁₂ : (Y₁ + Y₂).IsHermitian := hY₁.add hY₂
    let f : ℝ → ℝ := fun t => if 0 < t then t ^ s else 0
    have hf0 : f 0 = 0 := by simp [f]
    let S : Finset ℝ := insert 0
      (Finset.univ.image hY₁₂.eigenvalues ∪
        (Finset.univ.image hY₁.eigenvalues ∪ Finset.univ.image hY₂.eigenvalues))
    let Spos : Finset ℝ := S.erase 0
    let nodeList0 : ℝ → List ℝ := fun a => ((S.erase a).erase 0).toList ++ [0]
    have heval_zero : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
        (hXS : ∀ i, hX.eigenvalues i ∈ S),
        matPosRpow X s = ∑ a ∈ Spos, ((f a : ℂ) • lagrangeListMat (nodeList0 a) a X) := by
      intro X hX hXS
      let U : Matrix (Fin d) (Fin d) ℂ := hX.eigenvectorUnitary
      have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hX.eigenvectorUnitary
      have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hX.eigenvectorUnitary
      have hspec := isHermitian_spectral_eq hX
      rw [matPosRpow_eq_of_unitary_diag hX hU hUU hX.eigenvalues hspec s]
      conv_rhs => rw [hspec]
      have hpull : (∑ a ∈ Spos, ((f a : ℂ) •
          lagrangeListMat (nodeList0 a) a
            (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ))) =
          U * (∑ a ∈ Spos, Matrix.diagonal
            (fun i => ((f a * lagrangeListReal (nodeList0 a) a (hX.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [unitary_diag_lagrangeListMat hU hUU hX.eigenvalues (nodeList0 a) a,
          conj_unitary_diag_smul]
        have hfg : (fun i => (f a : ℂ) * (lagrangeListReal (nodeList0 a) a (hX.eigenvalues i) : ℂ)) =
            (fun i => ((f a * lagrangeListReal (nodeList0 a) a (hX.eigenvalues i) : ℝ) : ℂ)) := by
          ext i; push_cast; rfl
        rw [hfg]
      rw [hpull]
      congr 2; ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
        change (f (hX.eigenvalues i) : ℂ) = _
        congr 1
        by_cases h0 : hX.eigenvalues i = 0
        · rw [h0, hf0]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          have hmem0 : (0 : ℝ) ∈ nodeList0 a := by simp [nodeList0]
          rw [lagrangeListReal_eq_zero _ _ _ hmem0, mul_zero]
        · have hmem : hX.eigenvalues i ∈ Spos :=
            Finset.mem_erase.mpr ⟨h0, hXS i⟩
          rw [Finset.sum_eq_single (hX.eigenvalues i)]
          · have hnot : hX.eigenvalues i ∉ nodeList0 (hX.eigenvalues i) := by
              dsimp [nodeList0]
              simp only [List.mem_append, Finset.mem_toList, Finset.mem_erase,
                List.mem_singleton, not_or]
              exact ⟨fun h => h.2.1 rfl, h0⟩
            rw [lagrangeListReal_self _ _ hnot, mul_one]
          · intro a ha hne
            have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
            have hm_in : hX.eigenvalues i ∈ nodeList0 a := by
              dsimp [nodeList0]
              rw [List.mem_append]
              exact Or.inl (Finset.mem_toList.mpr
                (Finset.mem_erase.mpr ⟨h0, Finset.mem_erase.mpr ⟨hne.symm, hXS i⟩⟩))
            rw [lagrangeListReal_eq_zero _ _ _ hm_in, mul_zero]
          · intro hnot; exact False.elim (hnot hmem)
      · simp [diagonal_apply_ne _ hij]
    rw [heval_zero hY₁₂ (fun i => Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
        heval_zero hY₁ (fun i => Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))),
        heval_zero hY₂ (fun i => Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hlagrange_orth_add h12 h21 a ((S.erase a).erase 0).toList).1, smul_add]
  have hmatPosRpow_orth_sum : ∀ {d : ℕ} (T : Finset (Fin m)) (Y : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∀ c ∈ T, (Y c).IsHermitian) →
      (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Y c₁ * Y c₂ = 0) →
      ∀ s : ℝ, matPosRpow (∑ c ∈ T, Y c) s = ∑ c ∈ T, matPosRpow (Y c) s := by
    intro d T Y hYH horth s
    induction T using Finset.induction_on with
    | empty =>
      have h0 : matPosRpow (0 : Matrix (Fin d) (Fin d) ℂ) s = 0 := by
        have hdiag0 : (0 : Matrix (Fin d) (Fin d) ℂ) =
            (1 : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun _ : Fin d => ((0 : ℝ) : ℂ)) *
            (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp
        rw [matPosRpow_eq_of_unitary_diag isHermitian_zero
          (by simp : (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * 1 = 1)
          (by simp : (1 : Matrix (Fin d) (Fin d) ℂ) * 1ᴴ = 1)
          (fun _ => 0) hdiag0 s]
        simp
      simpa using h0
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hTH : (∑ c ∈ T, Y c).IsHermitian := by
        have hsub : ∀ c ∈ T, (Y c).IsHermitian :=
          fun c hc => hYH c (Finset.mem_insert_of_mem hc)
        clear ih horth ha hYH
        induction T using Finset.induction_on with
        | empty => exact isHermitian_zero
        | @insert b T' hb ih' =>
          rw [Finset.sum_insert hb]
          exact (hsub b (Finset.mem_insert_self b T')).add
            (ih' fun c hc => hsub c (Finset.mem_insert_of_mem hc))
      have h12 : Y a * (∑ c ∈ T, Y c) = 0 := by
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun c hc =>
          horth a (Finset.mem_insert_self a T) c (Finset.mem_insert_of_mem hc)
            (fun hac => ha (hac ▸ hc))
      have h21 : (∑ c ∈ T, Y c) * Y a = 0 := by
        rw [Matrix.sum_mul]
        refine Finset.sum_eq_zero fun c hc =>
          horth c (Finset.mem_insert_of_mem hc) a (Finset.mem_insert_self a T)
            (fun hca => ha (hca ▸ hc))
      rw [hmatPosRpow_orth_add (hYH a (Finset.mem_insert_self a T)) hTH h12 h21 s,
        ih (fun c hc => hYH c (Finset.mem_insert_of_mem hc))
          (fun c₁ hc₁ c₂ hc₂ hne =>
            horth c₁ (Finset.mem_insert_of_mem hc₁) c₂ (Finset.mem_insert_of_mem hc₂) hne)]
  -- Master identity for `matPosRpow (compress.apply H) s` when `H ∈ 𝒜` is Hermitian:
  -- `matPosRpow (compress.apply H) s = Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) * φ (matPosRpow H s)`!
  have hmatPosRpow_compress : ∀ {H : Matrix (Fin N) (Fin N) ℂ}, H ∈ 𝒜 → H.IsHermitian →
      ∀ s : ℝ, matPosRpow (compress.apply H) s =
        Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) * φ (matPosRpow H s) := by
    intro H hH_mem hH s
    have hPcH : compress.apply H = ∑ c : Fin m, ((k c : ℂ) • (Pc c * φ H)) := by
      rw [hcompress_eq_Dk_φ H]
      conv_lhs => rw [← Matrix.one_mul (Dk * φ H), ← hPc_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hPcDk : Pc c * Dk = (k c : ℂ) • Pc c := by
        dsimp [Pc, Dk]
        rw [diagonal_mul_diagonal]
        ext r q
        by_cases hrq : r = q
        · subst hrq
          simp only [diagonal_apply_eq, Matrix.smul_apply]
          by_cases hrc : rep r = c
          · simp [hrc]
          · simp [hrc]
        · simp [diagonal_apply_ne _ hrq]
      rw [← Matrix.mul_assoc, hPcDk, Matrix.smul_mul]
    have hPc_H : ∀ c : Fin m, (Pc c).IsHermitian := by
      intro c
      ext r q
      by_cases hrq : r = q
      · subst hrq; simp only [Pc, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
      · simp [Pc, conjTranspose_apply, diagonal_apply_ne _ hrq, diagonal_apply_ne _ (Ne.symm hrq)]
    have hφH : (φ H).IsHermitian := by rw [IsHermitian, ← hφ_star, hH.eq]
    have hblock_H : ∀ c : Fin m, ((k c : ℂ) • (Pc c * φ H)).IsHermitian := by
      intro c
      have h1 : (Pc c * φ H).IsHermitian := by
        rw [IsHermitian, conjTranspose_mul, hφH.eq, (hPc_H c).eq, hPc_comm_φ c H]
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, h1.eq]
    have hblock_orth : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ →
        ((k c₁ : ℂ) • (Pc c₁ * φ H)) * ((k c₂ : ℂ) • (Pc c₂ * φ H)) = 0 := by
      intro c₁ c₂ hne
      rw [Matrix.smul_mul, Matrix.mul_smul]
      have hmid : (Pc c₁ * φ H) * (Pc c₂ * φ H) = 0 := by
        calc
          (Pc c₁ * φ H) * (Pc c₂ * φ H)
              = φ H * (Pc c₁ * Pc c₂) * φ H := by
                  rw [hPc_comm_φ c₁ H]; simp [Matrix.mul_assoc]
          _ = 0 := by simp [hPc_mul c₁ c₂, hne]
      rw [hmid, smul_zero, smul_zero]
    rw [hPcH, hmatPosRpow_orth_sum Finset.univ _ (fun c _ => hblock_H c)
      (fun c₁ _ c₂ _ hne => hblock_orth c₁ c₂ hne) s]
    have hZcH_orth : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → (Zc c₁ * H) * (Zc c₂ * H) = 0 := by
      intro c₁ c₂ hne
      have hZc_comm : Zc c₁ * H = H * Zc c₁ := by
        dsimp [Zc]
        rw [Matrix.sum_mul, Matrix.mul_sum]
        have hL : (∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c₁), p r * H) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c₁),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c₁), p r * H * p q := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrc : rep r = c₁ := (Finset.mem_filter.mp hr).2
          conv_lhs => rw [← Matrix.mul_one (p r * H), ← hp_sum, Matrix.mul_sum]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
          have hqc : rep q ≠ c₁ := fun h => hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
          exact hblock_zero hH_mem r q (fun hrq => hqc (hrq.symm.trans hrc))
        have hR : (∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c₁), H * p q) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c₁),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c₁), p r * H * p q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqc : rep q = c₁ := (Finset.mem_filter.mp hq).2
          conv_lhs => rw [← Matrix.one_mul (H * p q), ← hp_sum, Matrix.sum_mul]
          simp_rw [← Matrix.mul_assoc]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
          have hrc : rep r ≠ c₁ := fun h => hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
          exact hblock_zero hH_mem r q (fun hrq => hrc (hrq.trans hqc))
        rw [hL, hR]
      have hZc_disj : Zc c₁ * Zc c₂ = 0 := by
        dsimp [Zc]
        rw [Matrix.sum_mul]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hrq : r ≠ q := fun h =>
          hne ((Finset.mem_filter.mp hr).2.symm.trans (h ▸ (Finset.mem_filter.mp hq).2))
        simp [hp_mul r q, hrq]
      calc
        (Zc c₁ * H) * (Zc c₂ * H) = H * (Zc c₁ * Zc c₂) * H := by
          rw [hZc_comm]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hZc_disj]; simp
    have hZc_H : ∀ c : Fin m, (Zc c * H).IsHermitian := by
      intro c
      have hZH : (Zc c).IsHermitian := by
        dsimp [Zc]; rw [IsHermitian, conjTranspose_sum]
        exact Finset.sum_congr rfl fun r _ => (hp_min r).1.2.1.eq
      -- Reuse `Zc c * H = H * Zc c`!
      have hcomm : Zc c * H = H * Zc c := by
        dsimp [Zc]
        rw [Matrix.sum_mul, Matrix.mul_sum]
        have hL : (∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c), p r * H) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c), p r * H * p q := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrc : rep r = c := (Finset.mem_filter.mp hr).2
          conv_lhs => rw [← Matrix.mul_one (p r * H), ← hp_sum, Matrix.mul_sum]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
          have hqc : rep q ≠ c := fun h => hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
          exact hblock_zero hH_mem r q (fun hrq => hqc (hrq.symm.trans hrc))
        have hR : (∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c), H * p q) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c), p r * H * p q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqc : rep q = c := (Finset.mem_filter.mp hq).2
          conv_lhs => rw [← Matrix.one_mul (H * p q), ← hp_sum, Matrix.sum_mul]
          simp_rw [← Matrix.mul_assoc]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
          have hrc : rep r ≠ c := fun h => hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
          exact hblock_zero hH_mem r q (fun hrq => hrc (hrq.trans hqc))
        rw [hL, hR]
      rw [IsHermitian, conjTranspose_mul, hH.eq, hZH.eq, ← hcomm]
    have hZc_sum_H : ∑ c : Fin m, (Zc c * H) = H := by
      rw [← Matrix.sum_mul]
      have hZ1 : ∑ c : Fin m, Zc c = 1 := by
        dsimp [Zc]
        rw [← Finset.sum_biUnion]
        · have hbu : Finset.univ.biUnion (fun c : Fin m =>
              Finset.univ.filter (fun r : Fin m => rep r = c)) = Finset.univ := by ext r; simp
          rw [hbu, hp_sum]
        · intro c₁ _ c₂ _ hne s hs₁ hs₂ x hx
          exact False.elim (hne ((Finset.mem_filter.mp (hs₁ hx)).2.symm.trans
            (Finset.mem_filter.mp (hs₂ hx)).2))
      rw [hZ1, Matrix.one_mul]
    -- Also `matPosRpow H s = ∑ c, matPosRpow (Zc c * H) s` by the same orthogonal sum lemma on `N`!
    -- Wait: let's just apply `hφ_matPosRpow` directly to `Zc c * H ∈ 𝒜`!
    have hPc_φH : ∀ c : Fin m, Pc c * φ H = φ (Zc c * H) := by
      intro c; rw [hφ_mul (hZc_mem c) hH_mem, hφ_Zc c]
    have hterm_c : ∀ c : Fin m,
        matPosRpow ((k c : ℂ) • (Pc c * φ H)) s =
          ((k c ^ s : ℝ) : ℂ) • φ (matPosRpow (Zc c * H) s) := by
      intro c
      have h1 : (Pc c * φ H).IsHermitian := by
        rw [hPc_φH c, IsHermitian, ← hφ_star, (hZc_H c).eq]
      rw [hmatPosRpow_smul_pos h1 (hk_pos c) s, hPc_φH c,
        ← hφ_matPosRpow (h𝒜.mul_mem (hZc_mem c) hH_mem) (hZc_H c) s]
    simp_rw [hterm_c]
    -- Note `Zc c * matPosRpow (Zc c * H) s = matPosRpow (Zc c * H) s`? Even simpler:
    -- `Pc c * φ (matPosRpow (Zc c * H) s) = φ (matPosRpow (Zc c * H) s)`!
    have hPc_absorb : ∀ c : Fin m,
        ((k c ^ s : ℝ) : ℂ) • φ (matPosRpow (Zc c * H) s) =
          Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) *
            φ (matPosRpow (Zc c * H) s) := by
      intro c
      have hPc_fix : Pc c * φ (matPosRpow (Zc c * H) s) = φ (matPosRpow (Zc c * H) s) := by
        rw [hφ_matPosRpow (h𝒜.mul_mem (hZc_mem c) hH_mem) (hZc_H c) s]
        let Xc := φ (Zc c * H)
        have hPcXc : Pc c * Xc = Xc := by
          dsimp [Xc]; rw [← hPc_φH c, ← Matrix.mul_assoc, hPc_mul c c]
          simp
        have hXc_H : Xc.IsHermitian := by
          dsimp [Xc]; rw [IsHermitian, ← hφ_star, (hZc_H c).eq]
        let f : ℝ → ℝ := fun t => if 0 < t then t ^ s else 0
        have hf0 : f 0 = 0 := by simp [f]
        let S : Finset ℝ := insert 0 (Finset.univ.image hXc_H.eigenvalues)
        let nodeList0 : ℝ → List ℝ := fun a => ((S.erase a).erase 0).toList ++ [0]
        have hevalXc : matPosRpow Xc s =
            ∑ a ∈ S.erase 0, ((f a : ℂ) • lagrangeListMat (nodeList0 a) a Xc) := by
          let V : Matrix (Fin m) (Fin m) ℂ := hXc_H.eigenvectorUnitary
          have hV : Vᴴ * V = 1 := unitary_conjTranspose_mul hXc_H.eigenvectorUnitary
          have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hXc_H.eigenvectorUnitary
          have hspec := isHermitian_spectral_eq hXc_H
          rw [matPosRpow_eq_of_unitary_diag hXc_H hV hVV hXc_H.eigenvalues hspec s]
          conv_rhs => rw [hspec]
          have hpull : (∑ a ∈ S.erase 0, ((f a : ℂ) •
              lagrangeListMat (nodeList0 a) a
                (V * Matrix.diagonal (fun r => (hXc_H.eigenvalues r : ℂ)) * Vᴴ))) =
              V * (∑ a ∈ S.erase 0, Matrix.diagonal
                (fun r => ((f a * lagrangeListReal (nodeList0 a) a (hXc_H.eigenvalues r) : ℝ) : ℂ))) * Vᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [unitary_diag_lagrangeListMat hV hVV hXc_H.eigenvalues (nodeList0 a) a,
              conj_unitary_diag_smul]
            have hfg : (fun r => (f a : ℂ) * (lagrangeListReal (nodeList0 a) a (hXc_H.eigenvalues r) : ℂ)) =
                (fun r => ((f a * lagrangeListReal (nodeList0 a) a (hXc_H.eigenvalues r) : ℝ) : ℂ)) := by
              ext r; push_cast; rfl
            rw [hfg]
          rw [hpull]
          congr 2; ext r q
          rw [Matrix.sum_apply]
          by_cases hrq : r = q
          · subst hrq
            simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
            change (f (hXc_H.eigenvalues r) : ℂ) = _
            congr 1
            have hmemS : hXc_H.eigenvalues r ∈ S :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))
            by_cases h0 : hXc_H.eigenvalues r = 0
            · rw [h0, hf0]; symm
              refine Finset.sum_eq_zero fun a _ => ?_
              have hm0 : (0 : ℝ) ∈ nodeList0 a := by simp [nodeList0]
              rw [lagrangeListReal_eq_zero _ _ _ hm0, mul_zero]
            · rw [Finset.sum_eq_single (hXc_H.eigenvalues r)]
              · have hnot : hXc_H.eigenvalues r ∉ nodeList0 (hXc_H.eigenvalues r) := by
                  dsimp [nodeList0]
                  simp only [List.mem_append, Finset.mem_toList, Finset.mem_erase,
                    List.mem_singleton, not_or]
                  exact ⟨fun h => h.2.1 rfl, h0⟩
                rw [lagrangeListReal_self _ _ hnot, mul_one]
              · intro a _ hne
                have hm_in : hXc_H.eigenvalues r ∈ nodeList0 a := by
                  dsimp [nodeList0]; rw [List.mem_append]
                  exact Or.inl (Finset.mem_toList.mpr
                    (Finset.mem_erase.mpr ⟨h0, Finset.mem_erase.mpr ⟨hne.symm, hmemS⟩⟩))
                rw [lagrangeListReal_eq_zero _ _ _ hm_in, mul_zero]
              · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨h0, hmemS⟩))
          · simp [diagonal_apply_ne _ hrq]
        rw [hevalXc, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
        congr 1
        rcases (hlagrange_orth_add (Y₁ := Xc) (Y₂ := 0) (by simp) (by simp)
          a ((S.erase a).erase 0).toList).2 with ⟨W₁, _, hW₁, _⟩
        dsimp [nodeList0]
        rw [hW₁, ← Matrix.mul_assoc, hPcXc]
      have hDkPc : Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) * Pc c =
          ((k c ^ s : ℝ) : ℂ) • Pc c := by
        dsimp [Pc]
        rw [diagonal_mul_diagonal]
        ext r q
        by_cases hrq : r = q
        · subst hrq
          simp only [diagonal_apply_eq, Matrix.smul_apply]
          by_cases hrc : rep r = c
          · simp [hrc]
          · simp [hrc]
        · simp [diagonal_apply_ne _ hrq]
      calc
        ((k c ^ s : ℝ) : ℂ) • φ (matPosRpow (Zc c * H) s)
            = (((k c ^ s : ℝ) : ℂ) • Pc c) * φ (matPosRpow (Zc c * H) s) := by
                rw [Matrix.smul_mul, hPc_fix]
        _ = (Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) * Pc c) *
              φ (matPosRpow (Zc c * H) s) := by rw [hDkPc]
        _ = Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) *
              φ (matPosRpow (Zc c * H) s) := by rw [Matrix.mul_assoc, hPc_fix]
    simp_rw [hPc_absorb, ← Matrix.mul_sum]
    congr 1
    have hφ_fin_sum : ∀ (T : Finset (Fin m)) (g : Fin m → Matrix (Fin N) (Fin N) ℂ),
        φ (∑ c ∈ T, g c) = ∑ c ∈ T, φ (g c) := by
      intro T g
      induction T using Finset.induction_on with
      | empty =>
        have h0 : φ 0 = 0 := by dsimp [φ]; rw [compress.apply_zero, Matrix.mul_zero]
        simpa using h0
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha, hφ_add, ih, Finset.sum_insert ha]
    rw [← hφ_fin_sum, ← hmatPosRpow_orth_sum Finset.univ (fun c => Zc c * H)
      (fun c _ => hZc_H c) (fun c₁ _ c₂ _ hne => hZcH_orth c₁ c₂ hne) s, hZc_sum_H]
  -- Helper: `diag(k(rep r)^s)` commutes with `φ M` for all `M`!
  have hDk_pow_comm_φ : ∀ (s : ℝ) (M : Matrix (Fin N) (Fin N) ℂ),
      Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) * φ M =
        φ M * Matrix.diagonal (fun r => ((k (rep r) ^ s : ℝ) : ℂ)) := by
    intro s M
    ext r q
    simp only [diagonal_mul, mul_diagonal, hφ_entry, hcompress_entry]
    by_cases hrq : rep r = rep q
    · simp only [hrq, ↓reduceIte]; ring
    · simp [hrq]
  -- Helper: trace of `matPosRpow H (p / 2)` for `IsPSD H` and `p > 0` equals `∑ i, (max ev 0)^(p/2)`!
  have htrace_matPosRpow_psd : ∀ {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : IsPSD H)
      {q : ℝ} (hq : 0 < q),
      (Matrix.trace (matPosRpow H q)).re =
        ∑ i : Fin d, (max (hH.1.eigenvalues i) 0) ^ q := by
    intro d H hH q hq
    let hHH := hH.1
    let U : Matrix (Fin d) (Fin d) ℂ := hHH.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hHH.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hHH.eigenvectorUnitary
    rw [matPosRpow_eq_of_unitary_diag hHH hU hUU hHH.eigenvalues (isHermitian_spectral_eq hHH) q,
        Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn := hH.eigenvalues_nonneg i
    rw [max_eq_left hnn]
    by_cases hpos : 0 < hHH.eigenvalues i
    · simp [hpos]
    · have hz : hHH.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hnn
      simp [hz, Real.zero_rpow (ne_of_gt hq)]
  -- 3. Proof of `preserve_schatten`
  have hpreserve_schatten :
      ∀ {A B : Matrix (Fin N) (Fin N) ℂ}, A ∈ 𝒜 → B ∈ 𝒜 → IsPSD A → IsPSD B →
        ∀ {u₀ v₀ : ℝ}, 0 ≤ u₀ → 0 ≤ v₀ → 0 < u₀ + v₀ →
          schattenNormPow (matPosRpow (compress.apply A) (u₀ / 2) *
            matPosRpow (compress.apply B) (v₀ / 2)) (2 / (u₀ + v₀)) =
          schattenNormPow (matPosRpow A (u₀ / 2) * matPosRpow B (v₀ / 2)) (2 / (u₀ + v₀)) := by
    intro A B hA_mem hB_mem hA hB u₀ v₀ _ _ huv_pos
    let p_exp : ℝ := 2 / (u₀ + v₀)
    have hp_pos : 0 < p_exp := div_pos (by norm_num) huv_pos
    have hp2_pos : 0 < p_exp / 2 := div_pos hp_pos (by norm_num)
    let M : Matrix (Fin N) (Fin N) ℂ := matPosRpow A (u₀ / 2) * matPosRpow B (v₀ / 2)
    have hAu_mem : matPosRpow A (u₀ / 2) ∈ 𝒜 := h𝒜.matPosRpow_mem hA_mem hA.1 (u₀ / 2)
    have hBv_mem : matPosRpow B (v₀ / 2) ∈ 𝒜 := h𝒜.matPosRpow_mem hB_mem hB.1 (v₀ / 2)
    have hM_mem : M ∈ 𝒜 := h𝒜.mul_mem hAu_mem hBv_mem
    have hMM_mem : M * Mᴴ ∈ 𝒜 := h𝒜.mul_mem hM_mem (h𝒜.star_mem hM_mem)
    let Mc : Matrix (Fin m) (Fin m) ℂ :=
      matPosRpow (compress.apply A) (u₀ / 2) * matPosRpow (compress.apply B) (v₀ / 2)
    have hMc_eq : Mc = Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)) * φ M := by
      dsimp [Mc, M]
      rw [hmatPosRpow_compress hA_mem hA.1 (u₀ / 2),
          hmatPosRpow_compress hB_mem hB.1 (v₀ / 2)]
      calc
        (Matrix.diagonal (fun r => ((k (rep r) ^ (u₀ / 2) : ℝ) : ℂ)) * φ (matPosRpow A (u₀ / 2))) *
          (Matrix.diagonal (fun r => ((k (rep r) ^ (v₀ / 2) : ℝ) : ℂ)) * φ (matPosRpow B (v₀ / 2)))
            = Matrix.diagonal (fun r => ((k (rep r) ^ (u₀ / 2) : ℝ) : ℂ)) *
              (φ (matPosRpow A (u₀ / 2)) *
                Matrix.diagonal (fun r => ((k (rep r) ^ (v₀ / 2) : ℝ) : ℂ))) *
              φ (matPosRpow B (v₀ / 2)) := by
                simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun r => ((k (rep r) ^ (u₀ / 2) : ℝ) : ℂ)) *
              Matrix.diagonal (fun r => ((k (rep r) ^ (v₀ / 2) : ℝ) : ℂ))) *
              (φ (matPosRpow A (u₀ / 2)) * φ (matPosRpow B (v₀ / 2))) := by
                rw [← hDk_pow_comm_φ (v₀ / 2) (matPosRpow A (u₀ / 2))]
                simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)) * φ M := by
                rw [diagonal_mul_diagonal, ← hφ_mul hAu_mem hBv_mem]
                congr 2; ext r
                rw [← Complex.ofReal_mul, ← Real.rpow_add (hk_pos (rep r)), add_div]
    have hMcMcH : Mc * Mcᴴ =
        Matrix.diagonal (fun r => ((k (rep r) ^ (u₀ + v₀) : ℝ) : ℂ)) * φ (M * Mᴴ) := by
      rw [hMc_eq, conjTranspose_mul, ← hφ_star M]
      have hD_H : (Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)) :=
        (isPSD_diagonal_of_nonneg _ fun r =>
          Real.rpow_nonneg (le_of_lt (hk_pos (rep r))) _).1.eq
      rw [hD_H]
      calc
        (Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)) * φ M) *
          (φ (Mᴴ) * Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)))
            = Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)) *
              ((φ M * φ (Mᴴ)) *
                Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ))) := by
                simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ)) *
              Matrix.diagonal (fun r => ((k (rep r) ^ ((u₀ + v₀) / 2) : ℝ) : ℂ))) *
              φ (M * Mᴴ) := by
                rw [← hφ_mul hM_mem (h𝒜.star_mem hM_mem),
                    ← hDk_pow_comm_φ ((u₀ + v₀) / 2) (M * Mᴴ), ← Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => ((k (rep r) ^ (u₀ + v₀) : ℝ) : ℂ)) * φ (M * Mᴴ) := by
                rw [diagonal_mul_diagonal]
                congr 2; ext r
                rw [← Complex.ofReal_mul, ← Real.rpow_add (hk_pos (rep r))]
                ring_nf
    -- Decompose `Mc * Mcᴴ` along `Pc c` to take `matPosRpow (\cdot) (p_exp / 2)`!
    have hMc_rpow : matPosRpow (Mc * Mcᴴ) (p_exp / 2) =
        Dk * φ (matPosRpow (M * Mᴴ) (p_exp / 2)) := by
      have hdecomp_Mc : Mc * Mcᴴ =
          ∑ c : Fin m, (((k c ^ (u₀ + v₀) : ℝ) : ℂ) • (Pc c * φ (M * Mᴴ))) := by
        rw [hMcMcH]
        conv_lhs => rw [← Matrix.one_mul (Matrix.diagonal _ * φ (M * Mᴴ)), ← hPc_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hPcD : Pc c * Matrix.diagonal (fun r => ((k (rep r) ^ (u₀ + v₀) : ℝ) : ℂ)) =
            ((k c ^ (u₀ + v₀) : ℝ) : ℂ) • Pc c := by
          dsimp [Pc]; rw [diagonal_mul_diagonal]
          ext r q
          by_cases hrq : r = q
          · subst hrq; simp only [diagonal_apply_eq, Matrix.smul_apply]
            by_cases hrc : rep r = c <;> simp [hrc]
          · simp [diagonal_apply_ne _ hrq]
        rw [← Matrix.mul_assoc, hPcD, Matrix.smul_mul]
      have hPc_H : ∀ c : Fin m, (Pc c).IsHermitian := by
        intro c; ext r q
        by_cases hrq : r = q
        · subst hrq; simp only [Pc, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
        · simp [Pc, conjTranspose_apply, diagonal_apply_ne _ hrq, diagonal_apply_ne _ (Ne.symm hrq)]
      have hφMM_H : (φ (M * Mᴴ)).IsHermitian := by
        rw [IsHermitian, ← hφ_star, (isPSD_mul_conjTranspose M).1.eq]
      have hblk_H : ∀ c : Fin m,
          (((k c ^ (u₀ + v₀) : ℝ) : ℂ) • (Pc c * φ (M * Mᴴ))).IsHermitian := by
        intro c
        have h1 : (Pc c * φ (M * Mᴴ)).IsHermitian := by
          rw [IsHermitian, conjTranspose_mul, hφMM_H.eq, (hPc_H c).eq, hPc_comm_φ c (M * Mᴴ)]
        rw [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, h1.eq]
      have hblk_orth : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ →
          (((k c₁ ^ (u₀ + v₀) : ℝ) : ℂ) • (Pc c₁ * φ (M * Mᴴ))) *
            (((k c₂ ^ (u₀ + v₀) : ℝ) : ℂ) • (Pc c₂ * φ (M * Mᴴ))) = 0 := by
        intro c₁ c₂ hne
        rw [Matrix.smul_mul, Matrix.mul_smul]
        have hmid : (Pc c₁ * φ (M * Mᴴ)) * (Pc c₂ * φ (M * Mᴴ)) = 0 := by
          calc
            (Pc c₁ * φ (M * Mᴴ)) * (Pc c₂ * φ (M * Mᴴ))
                = φ (M * Mᴴ) * (Pc c₁ * Pc c₂) * φ (M * Mᴴ) := by
                    rw [hPc_comm_φ c₁ (M * Mᴴ)]; simp [Matrix.mul_assoc]
            _ = 0 := by simp [hPc_mul c₁ c₂, hne]
        rw [hmid, smul_zero, smul_zero]
      rw [hdecomp_Mc, hmatPosRpow_orth_sum Finset.univ _ (fun c _ => hblk_H c)
        (fun c₁ _ c₂ _ hne => hblk_orth c₁ c₂ hne) (p_exp / 2)]
      -- Compare with `Dk * φ (matPosRpow (M * Mᴴ) (p_exp / 2))` via `matPosRpow (compress.apply (M * Mᴴ)) (p_exp / 2)`?
      -- Wait: `((k c ^ (u₀ + v₀)) ^ (p_exp / 2)) = k c ^ 1 = k c`!!
      have hexp_one : ∀ c : Fin m, (k c ^ (u₀ + v₀)) ^ (p_exp / 2) = k c := by
        intro c
        rw [← Real.rpow_mul (le_of_lt (hk_pos c))]
        have hmul1 : (u₀ + v₀) * (p_exp / 2) = 1 := by
          dsimp [p_exp]
          have hne : u₀ + v₀ ≠ 0 := ne_of_gt huv_pos
          field_simp [hne]
        rw [hmul1, Real.rpow_one]
      -- And from `hmatPosRpow_compress` at `s = 1`? No, at `s = p_exp / 2`, we ALREADY proved
      -- `∑ c, ((k c ^ s : ℝ) : ℂ) • matPosRpow (Pc c * φ H) s = diag(k(rep r)^s) * φ (matPosRpow H s)`!
      -- Even simpler: here `matPosRpow (((k c ^ (u₀+v₀))) • (Pc c * φ (M*Mᴴ))) (p_exp/2) = (k c) • matPosRpow (Pc c * φ (M*Mᴴ)) (p_exp/2)`!
      -- Let's evaluate `Dk * φ (matPosRpow (M * Mᴴ) (p_exp / 2))` directly:
      -- `Dk = diag(k(rep r)^1)`, while `hmatPosRpow_compress hMM_mem (isPSD_mul_conjTranspose M).1 (p_exp / 2)`
      -- had `k c ^ (p_exp / 2)`. Let's just use `Pc c * φ (M * Mᴴ) = φ (Zc c * (M * Mᴴ))` directly!
      have hMM_H : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
      have hZMM_comm_all : ∀ c : Fin m, Zc c * (M * Mᴴ) = (M * Mᴴ) * Zc c := by
        intro c
        dsimp [Zc]; rw [Matrix.sum_mul, Matrix.mul_sum]
        have hL : (∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c), p r * (M * Mᴴ)) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c), p r * (M * Mᴴ) * p q := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrc : rep r = c := (Finset.mem_filter.mp hr).2
          conv_lhs => rw [← Matrix.mul_one (p r * (M * Mᴴ)), ← hp_sum, Matrix.mul_sum]
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
          exact hblock_zero hMM_mem r q (fun hrq =>
            hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hrq.symm.trans hrc⟩))
        have hR : (∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c), (M * Mᴴ) * p q) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => rep r = c),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => rep q = c), p r * (M * Mᴴ) * p q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqc : rep q = c := (Finset.mem_filter.mp hq).2
          conv_lhs => rw [← Matrix.one_mul ((M * Mᴴ) * p q), ← hp_sum, Matrix.sum_mul]
          have hassoc : ∀ r : Fin m, p r * ((M * Mᴴ) * p q) = p r * (M * Mᴴ) * p q :=
            fun r => (Matrix.mul_assoc _ _ _).symm
          simp_rw [hassoc]
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
          exact hblock_zero hMM_mem r q (fun hrq =>
            hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq.trans hqc⟩))
        rw [hL, hR]
      have hZc_idem_all : ∀ c : Fin m, Zc c * Zc c = Zc c := by
        intro c
        dsimp [Zc]; rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single r]
        · exact (hp_min r).1.2.2
        · intro q _ hqr
          have hrq_ne : r ≠ q := Ne.symm hqr
          simp [hp_mul r q, hrq_ne]
        · intro hnot; exact False.elim (hnot hr)
      have hZH_all : ∀ c : Fin m, (Zc c).IsHermitian := by
        intro c; dsimp [Zc]; rw [IsHermitian, conjTranspose_sum]
        exact Finset.sum_congr rfl fun r _ => (hp_min r).1.2.1.eq
      have hZMM_H_all : ∀ c : Fin m, (Zc c * (M * Mᴴ)).IsHermitian := by
        intro c
        rw [IsHermitian, conjTranspose_mul, hMM_H.eq, (hZH_all c).eq, ← hZMM_comm_all c]
      have hZMM_psd_all : ∀ c : Fin m, IsPSD (Zc c * (M * Mᴴ)) := by
        intro c
        have heqZ : Zc c * (M * Mᴴ) = Zc c * (M * Mᴴ) * (Zc c)ᴴ := by
          rw [(hZH_all c).eq, Matrix.mul_assoc (Zc c) (M * Mᴴ) (Zc c),
            ← hZMM_comm_all c, ← Matrix.mul_assoc (Zc c) (Zc c) (M * Mᴴ), hZc_idem_all c]
        rw [heqZ]
        exact (isPSD_mul_conjTranspose M).conj (Zc c)
      have hZc_fix_all : ∀ c : Fin m,
          Zc c * matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2) =
            matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2) := by
        intro c
        have hY_fac : matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2) =
            (Zc c * (M * Mᴴ)) * matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2 - 1) := by
          conv_lhs => rw [← add_sub_cancel 1 (p_exp / 2), ← matPosRpow_mul_matPosRpow (hZMM_H_all c),
            matPosRpow_one_eq_self (hZMM_psd_all c)]
        conv_lhs => rw [hY_fac]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZc_idem_all c, ← hY_fac]
      have hPc_fix_all : ∀ c : Fin m,
          Pc c * φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2)) =
            φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2)) := by
        intro c
        rw [← hφ_Zc c, ← hφ_mul (hZc_mem c)
          (h𝒜.matPosRpow_mem (h𝒜.mul_mem (hZc_mem c) hMM_mem) (hZMM_H_all c) _), hZc_fix_all c]
      have hterm_c : ∀ c : Fin m,
          matPosRpow (((k c ^ (u₀ + v₀) : ℝ) : ℂ) • (Pc c * φ (M * Mᴴ))) (p_exp / 2) =
            Dk * (Pc c * φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2))) := by
        intro c
        have h1 : (Pc c * φ (M * Mᴴ)).IsHermitian := by
          rw [IsHermitian, conjTranspose_mul, hφMM_H.eq, (hPc_H c).eq, hPc_comm_φ c (M * Mᴴ)]
        rw [hmatPosRpow_smul_pos h1 (Real.rpow_pos_of_pos (hk_pos c) _) (p_exp / 2), hexp_one c]
        have hPcφ : Pc c * φ (M * Mᴴ) = φ (Zc c * (M * Mᴴ)) := by
          rw [hφ_mul (hZc_mem c) hMM_mem, hφ_Zc c]
        rw [hPcφ, ← hφ_matPosRpow (h𝒜.mul_mem (hZc_mem c) hMM_mem) (hZMM_H_all c) (p_exp / 2)]
        have hDkPc : Dk * Pc c = (k c : ℂ) • Pc c := by
          dsimp [Dk, Pc]; rw [diagonal_mul_diagonal]
          ext r q
          by_cases hrq : r = q
          · subst hrq; simp only [diagonal_apply_eq, Matrix.smul_apply]
            by_cases hrc : rep r = c <;> simp [hrc]
          · simp [diagonal_apply_ne _ hrq]
        calc
          (k c : ℂ) • φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2))
              = ((k c : ℂ) • Pc c) * φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2)) := by
                  rw [Matrix.smul_mul, hPc_fix_all c]
          _ = (Dk * Pc c) * φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2)) := by rw [hDkPc]
          _ = Dk * (Pc c * φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2))) := by
                rw [Matrix.mul_assoc]
      simp_rw [hterm_c, ← Matrix.mul_sum]
      congr 1
      have hsum_φ : (∑ c : Fin m, Pc c * φ (matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2))) =
          φ (∑ c : Fin m, matPosRpow (Zc c * (M * Mᴴ)) (p_exp / 2)) := by
        have hφ_fin : ∀ (T : Finset (Fin m)) (g : Fin m → Matrix (Fin N) (Fin N) ℂ),
            φ (∑ c ∈ T, g c) = ∑ c ∈ T, φ (g c) := by
          intro T g
          induction T using Finset.induction_on with
          | empty =>
            have h0 : φ 0 = 0 := by dsimp [φ]; rw [compress.apply_zero, Matrix.mul_zero]
            simpa using h0
          | @insert a T ha ih =>
            rw [Finset.sum_insert ha, hφ_add, ih, Finset.sum_insert ha]
        rw [hφ_fin]
        exact Finset.sum_congr rfl fun c _ => hPc_fix_all c
      rw [hsum_φ]
      congr 1
      have hZMM_orth_all : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ →
          (Zc c₁ * (M * Mᴴ)) * (Zc c₂ * (M * Mᴴ)) = 0 := by
        intro c₁ c₂ hne
        have hdisj : Zc c₁ * Zc c₂ = 0 := by
          dsimp [Zc]; rw [Matrix.sum_mul]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [Matrix.mul_sum]; refine Finset.sum_eq_zero fun q hq => ?_
          have hrq : r ≠ q := fun h =>
            hne ((Finset.mem_filter.mp hr).2.symm.trans (h ▸ (Finset.mem_filter.mp hq).2))
          simp [hp_mul r q, hrq]
        calc
          (Zc c₁ * (M * Mᴴ)) * (Zc c₂ * (M * Mᴴ))
              = (M * Mᴴ) * (Zc c₁ * Zc c₂) * (M * Mᴴ) := by
                  rw [hZMM_comm_all c₁]; simp [Matrix.mul_assoc]
          _ = 0 := by rw [hdisj]; simp
      have hZsum : ∑ c : Fin m, (Zc c * (M * Mᴴ)) = M * Mᴴ := by
        rw [← Matrix.sum_mul]
        have hZ1 : ∑ c : Fin m, Zc c = 1 := by
          dsimp [Zc]; rw [← Finset.sum_biUnion]
          · have hbu : Finset.univ.biUnion (fun c : Fin m =>
                Finset.univ.filter (fun r : Fin m => rep r = c)) = Finset.univ := by ext r; simp
            rw [hbu, hp_sum]
          · intro c₁ _ c₂ _ hne s hs₁ hs₂ x hx
            exact False.elim (hne ((Finset.mem_filter.mp (hs₁ hx)).2.symm.trans
              (Finset.mem_filter.mp (hs₂ hx)).2))
        rw [hZ1, Matrix.one_mul]
      rw [← hmatPosRpow_orth_sum Finset.univ _ (fun c _ => hZMM_H_all c)
        (fun c₁ _ c₂ _ hne => hZMM_orth_all c₁ c₂ hne) (p_exp / 2), hZsum]
    -- Take traces on both sides!
    unfold schattenNormPow
    change (∑ r : Fin m, (max ((isPSD_mul_conjTranspose Mc).1.eigenvalues r) 0) ^ (p_exp / 2)) =
      (∑ i : Fin N, (max ((isPSD_mul_conjTranspose M).1.eigenvalues i) 0) ^ (p_exp / 2))
    rw [← htrace_matPosRpow_psd (isPSD_mul_conjTranspose Mc) hp2_pos,
        ← htrace_matPosRpow_psd (isPSD_mul_conjTranspose M) hp2_pos,
        hMc_rpow, htr_Dk_φ]
  -- 4. Proof of `preserve_origin_opNorm`
  have hpreserve_origin_opNorm :
      ∀ {A B : Matrix (Fin N) (Fin N) ℂ}, A ∈ 𝒜 → B ∈ 𝒜 → IsPSD A → IsPSD B →
        opNorm (supportProj (compress.apply A) * supportProj (compress.apply B)) =
        opNorm (supportProj A * supportProj B) := by
    intro A B hA_mem hB_mem hA hB
    let W : Matrix (Fin N) (Fin N) ℂ := supportProj A * supportProj B
    have hPA_mem : supportProj A ∈ 𝒜 := h𝒜.matPosRpow_mem hA_mem hA.1 0
    have hPB_mem : supportProj B ∈ 𝒜 := h𝒜.matPosRpow_mem hB_mem hB.1 0
    have hW_mem : W ∈ 𝒜 := h𝒜.mul_mem hPA_mem hPB_mem
    let H : Matrix (Fin N) (Fin N) ℂ := W * Wᴴ
    have hH_mem : H ∈ 𝒜 := h𝒜.mul_mem hW_mem (h𝒜.star_mem hW_mem)
    have hH_psd : IsPSD H := isPSD_mul_conjTranspose W
    let Wc : Matrix (Fin m) (Fin m) ℂ :=
      supportProj (compress.apply A) * supportProj (compress.apply B)
    have hWc_eq : Wc = φ W := by
      change matPosRpow (compress.apply A) 0 * matPosRpow (compress.apply B) 0 = φ W
      rw [hmatPosRpow_compress hA_mem hA.1 0, hmatPosRpow_compress hB_mem hB.1 0]
      have hD0 : Matrix.diagonal (fun r : Fin m => ((k (rep r) ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
        ext r q
        by_cases hrq : r = q
        · subst hrq; simp [Real.rpow_zero]
        · simp [diagonal_apply_ne _ hrq, Matrix.one_apply_ne hrq]
      rw [hD0, Matrix.one_mul, Matrix.one_mul]
      exact (hφ_mul hPA_mem hPB_mem).symm
    have hWcWcH : Wc * Wcᴴ = φ H := by
      rw [hWc_eq, ← hφ_star W, ← hφ_mul hW_mem (h𝒜.star_mem hW_mem)]
    -- Show `sup' (max ev(Wc*Wcᴴ) 0) = sup' (max ev(H) 0)` via eigenspace trace equivalence!
    simp only [opNorm, hm_pos, hN, ↓reduceDIte]
    congr 1
    let hHc : (Wc * Wcᴴ).IsHermitian := (isPSD_mul_conjTranspose Wc).1
    let hHN : (W * Wᴴ).IsHermitian := hH_psd.1
    have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hne_N : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    -- Key eigenvalue range equivalence for `H` and `φ H = Wc * Wcᴴ`:
    have hev_iff : ∀ μ : ℝ, (∃ r : Fin m, hHc.eigenvalues r = μ) ↔
        (∃ i : Fin N, hHN.eigenvalues i = μ) := by
      intro μ
      let fμ : ℝ → ℝ := fun t => if t = μ then 1 else 0
      let UN : Matrix (Fin N) (Fin N) ℂ := hHN.eigenvectorUnitary
      have hUN : UNᴴ * UN = 1 := unitary_conjTranspose_mul hHN.eigenvectorUnitary
      let hφH : (φ H).IsHermitian := by rw [← hWcWcH]; exact hHc
      let V : Matrix (Fin m) (Fin m) ℂ := hφH.eigenvectorUnitary
      let Pμ : Matrix (Fin m) (Fin m) ℂ :=
        V * Matrix.diagonal (fun r => (fμ (hφH.eigenvalues r) : ℂ)) * Vᴴ
      have hspec_tr : Matrix.trace (UN * Matrix.diagonal (fun i => (fμ (hHN.eigenvalues i) : ℂ)) * UNᴴ) =
          Matrix.trace (Dk * Pμ) := by
        have hφ_ev : φ (UN * Matrix.diagonal (fun i => (fμ (hHN.eigenvalues i) : ℂ)) * UNᴴ) = Pμ :=
          hφ_spectral_fun hH_mem hHN fμ
        rw [← hφ_ev, htr_Dk_φ]
      have hL_re : (Matrix.trace
          (UN * Matrix.diagonal (fun i => (fμ (hHN.eigenvalues i) : ℂ)) * UNᴴ)).re =
          ∑ i : Fin N, fμ (hHN.eigenvalues i) := by
        rw [Matrix.trace_mul_cycle UN _ UNᴴ, hUN, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag]
      have hV : Vᴴ * V = 1 := unitary_conjTranspose_mul hφH.eigenvectorUnitary
      have hPμ_psd : IsPSD Pμ :=
        (isPSD_diagonal_of_nonneg (fun r => fμ (hφH.eigenvalues r))
          (fun r => by dsimp [fμ]; split_ifs <;> norm_num)).conj V
      -- Note `(Tr (Dk * Pμ)).re = ∑ r, k (rep r) * (Pμ r r).re` with `k (rep r) ≥ 1` and `(Pμ r r).re ≥ 0`!
      have hR_re : (Matrix.trace (Dk * Pμ)).re = ∑ r : Fin m, k (rep r) * (Pμ r r).re := by
        simp only [Dk, Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hPμ_tr : (Matrix.trace Pμ).re = ∑ r : Fin m, fμ (hHc.eigenvalues r) := by
        have hsum_eq := (unitary_diag_fun_eq
          (unitary_conjTranspose_mul hφH.eigenvectorUnitary)
          (unitary_mul_conjTranspose hφH.eigenvectorUnitary)
          (unitary_conjTranspose_mul hHc.eigenvectorUnitary)
          (unitary_mul_conjTranspose hHc.eigenvectorUnitary)
          hφH.eigenvalues hHc.eigenvalues
          ((isHermitian_spectral_eq hφH).symm.trans (by rw [← hWcWcH]; exact isHermitian_spectral_eq hHc))
          fμ).2
        dsimp [Pμ]
        rw [Matrix.trace_mul_cycle V _ Vᴴ, hV, Matrix.one_mul]
        simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]
        exact hsum_eq
      have hre_eq : ∑ i : Fin N, fμ (hHN.eigenvalues i) =
          ∑ r : Fin m, k (rep r) * (Pμ r r).re := by
        have h := congrArg Complex.re hspec_tr
        rw [hL_re, hR_re] at h
        exact h
      constructor
      · rintro ⟨r₀, hr₀⟩
        have hPμ_pos : 0 < (Matrix.trace Pμ).re := by
          rw [hPμ_tr]
          exact Finset.sum_pos' (fun r _ => by dsimp [fμ]; split_ifs <;> norm_num)
            ⟨r₀, Finset.mem_univ r₀, by simp [fμ, hr₀]⟩
        have hDkP_pos : 0 < ∑ r : Fin m, k (rep r) * (Pμ r r).re := by
          have hle : (Matrix.trace Pμ).re ≤ ∑ r : Fin m, k (rep r) * (Pμ r r).re := by
            simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
            refine Finset.sum_le_sum fun r _ => ?_
            calc
              (Pμ r r).re = 1 * (Pμ r r).re := (one_mul _).symm
              _ ≤ k (rep r) * (Pμ r r).re :=
                mul_le_mul_of_nonneg_right (hk_ge_one (rep r)) (hPμ_psd.diag_re_nonneg r)
          linarith
        rw [← hre_eq] at hDkP_pos
        by_contra hno
        have hz : (∑ i : Fin N, fμ (hHN.eigenvalues i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne : hHN.eigenvalues i ≠ μ := fun h => hno ⟨i, h⟩
            simp [fμ, hne]
        linarith
      · rintro ⟨i₀, hi₀⟩
        have hL_pos : 0 < ∑ i : Fin N, fμ (hHN.eigenvalues i) :=
          Finset.sum_pos' (fun i _ => by dsimp [fμ]; split_ifs <;> norm_num)
            ⟨i₀, Finset.mem_univ i₀, by simp [fμ, hi₀]⟩
        rw [hre_eq] at hL_pos
        have hPμ_pos : 0 < (Matrix.trace Pμ).re := by
          by_contra hnp
          have htr0 : (Matrix.trace Pμ).re = 0 :=
            le_antisymm (not_lt.mp hnp) hPμ_psd.trace_re_nonneg
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at htr0
          have hall0 : ∀ r : Fin m, (Pμ r r).re = 0 := fun r =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hPμ_psd.diag_re_nonneg q)).mp
              htr0 r (Finset.mem_univ r)
          have hDk0 : (∑ r : Fin m, k (rep r) * (Pμ r r).re) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hall0 r, mul_zero]
          linarith
        rw [hPμ_tr] at hPμ_pos
        by_contra hno
        have hz : (∑ r : Fin m, fμ (hHc.eigenvalues r)) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : hHc.eigenvalues r ≠ μ := fun h => hno ⟨r, h⟩
            simp [fμ, hne]
        linarith
    apply le_antisymm
    · refine Finset.sup'_le hne_m _ fun r _ => ?_
      rcases (hev_iff (hHc.eigenvalues r)).mp ⟨r, rfl⟩ with ⟨i, hi⟩
      rw [← hi]
      exact Finset.le_sup' (fun k => max (hHN.eigenvalues k) 0) (Finset.mem_univ i)
    · refine Finset.sup'_le hne_N _ fun i _ => ?_
      rcases (hev_iff (hHN.eigenvalues i)).mpr ⟨i, rfl⟩ with ⟨r, hr⟩
      rw [← hr]
      exact Finset.le_sup' (fun k => max (hHc.eigenvalues k) 0) (Finset.mem_univ r)
  exact ⟨{
    D := m
    hD_pos := hm_pos
    compress := compress
    recover := recover
    projFamily := p
    proj_mem := fun r => (hp_min r).1.1
    proj_ne_zero := fun r => (hp_min r).2.1
    proj_mul := hp_mul
    round_trip := hround_trip
    preserve_schatten := hpreserve_schatten
    preserve_origin_opNorm := hpreserve_origin_opNorm
  }⟩

/-! ## 5. `S_n`-Invariant Subalgebra on `(ℂ^d)^{⊗ n}` and `(n + 1)^{d²}` Dimension Bound -/

/-- Direct equivalence `(Fin n → α) × α ≃ (Fin (n + 1) → α)` appending at the last slot. -/
def tupleSnocEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by
    ext t
    · simp [Fin.init]
    · simp
  right_inv f := Fin.snoc_init_self f

/-- Canonical index equivalence `Fin (d ^ n) ≃ (Fin n → Fin d)` compatible with `matTensorPow`. -/
def tupleEquivPow (d : ℕ) : (n : ℕ) → Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun ⟨i, hi⟩ => by
        have hi1 : i < 1 := hi
        ext
        dsimp
        omega
      right_inv := fun f => funext fun x => Fin.elim0 x }
  | n + 1 =>
    finProdFinEquiv.symm.trans
      (((tupleEquivPow d n).prodCongr (Equiv.refl (Fin d))).trans
        (tupleSnocEquiv (Fin d) n))

lemma matTensorPow_apply_tuple {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (x y : Fin n → Fin d),
      matTensorPow A n ((tupleEquivPow d n).symm x) ((tupleEquivPow d n).symm y) =
        ∏ t : Fin n, A (x t) (y t)
  | 0, x, y => by
    change (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 1
    simp
  | n + 1, x, y => by
    let px := (tupleSnocEquiv (Fin d) n).symm x
    let py := (tupleSnocEquiv (Fin d) n).symm y
    have hx_symm : (tupleEquivPow d (n + 1)).symm x =
        finProdFinEquiv ((tupleEquivPow d n).symm px.1, px.2) := rfl
    have hy_symm : (tupleEquivPow d (n + 1)).symm y =
        finProdFinEquiv ((tupleEquivPow d n).symm py.1, py.2) := rfl
    change (matTensorPow A n ⊗ₘ A)
        ((tupleEquivPow d (n + 1)).symm x) ((tupleEquivPow d (n + 1)).symm y) = _
    rw [hx_symm, hy_symm, matTensor_apply]
    simp only [Equiv.symm_apply_apply]
    rw [matTensorPow_apply_tuple A n px.1 py.1]
    have hx_snoc : Fin.snoc px.1 px.2 = x :=
      (tupleSnocEquiv (Fin d) n).apply_symm_apply x
    have hy_snoc : Fin.snoc py.1 py.2 = y :=
      (tupleSnocEquiv (Fin d) n).apply_symm_apply y
    conv_rhs => rw [← hx_snoc, ← hy_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The permutation-invariant unital `*-`subalgebra `𝒜_{d, n} ⊆ M_{d^n}(ℂ)`. -/
def symSubalg (d n : ℕ) : Set (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) :=
  { M | ∀ (π : Equiv.Perm (Fin n)) (x y : Fin n → Fin d),
      M ((tupleEquivPow d n).symm (x ∘ π)) ((tupleEquivPow d n).symm (y ∘ π)) =
        M ((tupleEquivPow d n).symm x) ((tupleEquivPow d n).symm y) }

lemma isUnitalStarSubalg_symSubalg (d n : ℕ) : IsUnitalStarSubalg (symSubalg d n) where
  zero_mem := fun _ _ _ => rfl
  one_mem := by
    intro π x y
    have hiff : (tupleEquivPow d n).symm (x ∘ π) = (tupleEquivPow d n).symm (y ∘ π) ↔
        (tupleEquivPow d n).symm x = (tupleEquivPow d n).symm y := by
      rw [Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
      constructor
      · intro h
        funext t
        have ht := congrFun h (π.symm t)
        simpa [Function.comp] using ht
      · intro h; rw [h]
    by_cases hxy : (tupleEquivPow d n).symm x = (tupleEquivPow d n).symm y
    · have hxy' : (tupleEquivPow d n).symm (x ∘ π) = (tupleEquivPow d n).symm (y ∘ π) :=
        hiff.mpr hxy
      rw [hxy, hxy', Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne (fun h => hxy (hiff.mp h))]
  add_mem := fun hX hY π x y => by
    simp only [Matrix.add_apply]; rw [hX π x y, hY π x y]
  sub_mem := fun hX hY π x y => by
    simp only [Matrix.sub_apply]; rw [hX π x y, hY π x y]
  smul_mem := by
    intro c X hX π x y
    simp only [Matrix.smul_apply]; rw [hX π x y]
  mul_mem := by
    intro X Y hX hY π x y
    simp only [Matrix.mul_apply]
    let e : Fin (d ^ n) ≃ Fin (d ^ n) :=
      (tupleEquivPow d n).trans ((Equiv.piCongrLeft' (fun _ => Fin d) π).symm.trans
        (tupleEquivPow d n).symm)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    let z : Fin n → Fin d := tupleEquivPow d n k
    have hk : k = (tupleEquivPow d n).symm z := ((tupleEquivPow d n).symm_apply_apply k).symm
    have hek : e k = (tupleEquivPow d n).symm (z ∘ π) := by
      dsimp [e, z]
      congr 1
      funext t
      simp [Equiv.piCongrLeft']
    rw [hek, hk, hX π x z, hY π z y]
  star_mem := fun hX π x y => by
    simp only [conjTranspose_apply]; rw [hX π y x]

lemma matTensorPow_mem_symSubalg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    matTensorPow A n ∈ symSubalg d n := by
  intro π x y
  rw [matTensorPow_apply_tuple, matTensorPow_apply_tuple]
  exact Fintype.prod_equiv π _ _ (fun _ => rfl)

/-- Joint pair-count histogram (type) of `(x, y) : (Fin n → Fin d)²`. -/
def jointType {d n : ℕ} (x y : Fin n → Fin d) : (Fin d × Fin d) → Fin (n + 1) :=
  fun ab =>
    ⟨(Finset.univ.filter (fun t : Fin n => (x t, y t) = ab)).card,
     Nat.lt_succ_of_le (by simpa using (Finset.card_le_univ
       (Finset.univ.filter (fun t : Fin n => (x t, y t) = ab))))⟩

lemma symSubalg_eq_of_jointType_eq {d n : ℕ}
    {M : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hM : M ∈ symSubalg d n)
    {x₁ y₁ x₂ y₂ : Fin n → Fin d} (hjt : jointType x₁ y₁ = jointType x₂ y₂) :
    M ((tupleEquivPow d n).symm x₁) ((tupleEquivPow d n).symm y₁) =
      M ((tupleEquivPow d n).symm x₂) ((tupleEquivPow d n).symm y₂) := by
  classical
  let f₁ : Fin n → Fin d × Fin d := fun t => (x₁ t, y₁ t)
  let f₂ : Fin n → Fin d × Fin d := fun t => (x₂ t, y₂ t)
  have hcard : ∀ ab : Fin d × Fin d,
      Fintype.card { t : Fin n // f₂ t = ab } = Fintype.card { t : Fin n // f₁ t = ab } := by
    intro ab
    have h := congrArg Fin.val (congrFun hjt ab)
    simp only [jointType] at h
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofFiberEquiv (f := f₂) (g := f₁) (fun ab => Fintype.equivOfCardEq (hcard ab))
  have hπ : ∀ t : Fin n, f₁ (π t) = f₂ t := fun t =>
    Equiv.ofFiberEquiv_map (fun ab => Fintype.equivOfCardEq (hcard ab)) t
  have hx : x₁ ∘ π = x₂ := funext fun t => (Prod.mk.inj (hπ t)).1
  have hy : y₁ ∘ π = y₂ := funext fun t => (Prod.mk.inj (hπ t)).2
  rw [← hx, ← hy]
  exact (hM π x₁ y₁).symm

/-- Polynomial-dimension symmetric compression theorem: for every `d ≥ 1` and `n ≥ 0`,
    there exists a lossless `StarSubalgCompression (symSubalg d n)` of dimension
    `1 ≤ D_n ≤ (n + 1) ^ (d ^ 2)`, compressing `(A^{⊗ n}, B^{⊗ n})` simultaneously for ALL
    `d × d` matrices `A, B`. -/
theorem exists_symmetric_tensorPow_compression (d n : ℕ) (hd : 0 < d) :
    ∃ C : StarSubalgCompression (symSubalg d n),
      C.D ≤ (n + 1) ^ (d ^ 2) := by
  classical
  have hN : 0 < d ^ n := pow_pos hd n
  rcases exists_starSubalgCompression hN (isUnitalStarSubalg_symSubalg d n) with ⟨C⟩
  refine ⟨C, ?_⟩
  let TypeSpace := (Fin d × Fin d) → Fin (n + 1)
  -- Linear evaluation map from `M_{d^n}(ℂ)` to `TypeSpace → ℂ`
  let evalMap : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] (TypeSpace → ℂ) :=
    { toFun := fun M τ =>
        if h : ∃ p q : Fin (d ^ n),
            jointType (tupleEquivPow d n p) (tupleEquivPow d n q) = τ then
          M h.choose h.choose_spec.choose
        else 0
      map_add' := fun M₁ M₂ => by
        ext τ; dsimp; split_ifs <;> simp
      map_smul' := fun c M => by
        ext τ; dsimp; split_ifs <;> simp }
  have heval_eq_zero : ∀ {M : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ},
      M ∈ symSubalg d n → evalMap M = 0 → M = 0 := by
    intro M hM he0
    ext p q
    let τ := jointType (tupleEquivPow d n p) (tupleEquivPow d n q)
    have hex : ∃ p' q' : Fin (d ^ n),
        jointType (tupleEquivPow d n p') (tupleEquivPow d n q') = τ := ⟨p, q, rfl⟩
    have hval := congrFun he0 τ
    dsimp [evalMap] at hval
    simp only [hex, ↓reduceDIte] at hval
    have hsame := symSubalg_eq_of_jointType_eq hM hex.choose_spec.choose_spec
    simp only [Equiv.symm_apply_apply] at hsame
    rw [← hsame, hval, Matrix.zero_apply]
  have hlin : LinearIndependent ℂ (fun r : Fin C.D => evalMap (C.projFamily r)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r₀
    have hmap : evalMap (∑ r : Fin C.D, g r • C.projFamily r) = 0 := by
      rwa [map_sum, Finset.sum_congr rfl (fun r _ => map_smul evalMap (g r) (C.projFamily r))]
    have hmem : (∑ r : Fin C.D, g r • C.projFamily r) ∈ symSubalg d n :=
      (isUnitalStarSubalg_symSubalg d n).sum_mem Finset.univ _ fun r _ =>
        (isUnitalStarSubalg_symSubalg d n).smul_mem (g r) (C.proj_mem r)
    have hsum0 := heval_eq_zero hmem hmap
    have hmul0 := congrArg (fun M => C.projFamily r₀ * M) hsum0
    simp only [Matrix.mul_zero, Matrix.mul_sum, Matrix.mul_smul] at hmul0
    rw [Finset.sum_eq_single r₀] at hmul0
    · rw [C.proj_mul r₀ r₀] at hmul0
      simp only [↓reduceIte] at hmul0
      rcases smul_eq_zero.mp hmul0 with hg0 | hp0
      · exact hg0
      · exact False.elim (C.proj_ne_zero r₀ hp0)
    · intro r _ hne
      have hr_ne : r₀ ≠ r := Ne.symm hne
      simp [C.proj_mul r₀ r, hr_ne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r₀))
  have hcard_le := hlin.fintype_card_le_finrank
  have hfinrank : Module.finrank ℂ (TypeSpace → ℂ) = (n + 1) ^ (d ^ 2) := by
    rw [Module.finrank_pi (R := ℂ)]
    dsimp [TypeSpace]
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← sq]
  simpa [Fintype.card_fin, hfinrank] using hcard_le

end ZeroInterDuality

