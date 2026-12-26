module

public import CatalystCenterPetz.SpectralLoewnerCalculus
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Fintype.Card

/-!
# Finite-Dimensional Unital `*-`Subalgebras, Minimal Central Projections, and Unitary Block Compression

This module establishes from first principles (without black-box Wedderburn libraries) the
complete finite-dimensional matrix `*-`subalgebra structure required by both pillars:

1. **Unital `*-`Subalgebras (`IsUnitalStarSubalg`), Commutants (`starCommutant`), and Generated
   `*-`Algebras (`StarGen`)**:
   - Polynomial Lagrange interpolation spectral closure (`spectral_fun_mem`), proving that any
     unital `*-`subalgebra `𝒜 ⊆ M_N(ℂ)` is closed under arbitrary real spectral functions of
     Hermitian elements;
   - Decomposition of the identity into pairwise orthogonal minimal projections
     (`exists_minProj_list_of_projIn`) and the corner scalar theorem (`minProj_corner_eq_smul`:
     `p * M * p = (Tr(p * M * p) / Tr(p)) • p`).
2. **Minimal Central Projections & Commutant Trace Factorization
   (`exists_minimal_central_projections`)**:
   - Decomposes `1 ∈ M_N(ℂ)` into minimal nonzero central projections `P_j ∈ 𝒜 ∩ 𝒜'` such that
     for EVERY `B ∈ 𝒜` and EVERY commutant element `Q ∈ 𝒜'`,
     `Tr(P_j * Q * B) = Tr(P_j * B) * Tr(P_j * Q) / Tr(P_j)`.
3. **Explicit Unitary Direct-Sum Block Tree & Lossless `CPTPMap` Compression / Recovery
   (`exists_starSubalg_unitary_block_compression` &
   `exists_symSubalg_unitary_block_compression`)**:
   - Constructs a positive-dimensional binary direct-sum tree `T : BlockTree`, a global unitary
     `W` on `ℂ^N`, block isometric compressions `φ_ℓ`, and lossless finite-Kraus channels
     `compress : CPTPMap N T.compDim` and `recover : CPTPMap T.compDim N`, proving that for the
     permutation-invariant subalgebra `symSubalg d n` on `(ℂ^d)^{⊗ n}`,
     `1 ≤ T.compDim ≤ (n + 1) ^ (d ^ 2)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Unital `*-`Subalgebras, Commutants, and Lagrange Spectral Closure -/

/-- A subset `𝒜 ⊆ M_N(ℂ)` forming a unital complex `*-`subalgebra. -/
structure IsUnitalStarSubalg {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)) : Prop where
  zero_mem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ 𝒜
  one_mem : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ 𝒜
  add_mem : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → X + Y ∈ 𝒜
  sub_mem : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → X - Y ∈ 𝒜
  smul_mem : ∀ (c : ℂ) {X}, X ∈ 𝒜 → c • X ∈ 𝒜
  mul_mem : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → X * Y ∈ 𝒜
  star_mem : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜

/-- The commutant `𝒜' = { Q ∈ M_N(ℂ) | ∀ X ∈ 𝒜, Q * X = X * Q }`. -/
def starCommutant {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)) :
    Set (Matrix (Fin N) (Fin N) ℂ) :=
  { Q | ∀ X ∈ 𝒜, Q * X = X * Q }

/-- Unital `*-`subalgebra generated inductively by a family of matrices `G : ι → M_N(ℂ)`. -/
inductive StarGen {N : ℕ} {ι : Type*} (G : ι → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ → Prop
  | gen (i : ι) : StarGen G (G i)
  | zero : StarGen G 0
  | one : StarGen G 1
  | add {X Y} : StarGen G X → StarGen G Y → StarGen G (X + Y)
  | sub {X Y} : StarGen G X → StarGen G Y → StarGen G (X - Y)
  | smul (c : ℂ) {X} : StarGen G X → StarGen G (c • X)
  | mul {X Y} : StarGen G X → StarGen G Y → StarGen G (X * Y)
  | star {X} : StarGen G X → StarGen G (Xᴴ)

/-- Subset `{ X | StarGen G X } ⊆ M_N(ℂ)` forming the generated unital `*-`subalgebra. -/
def starGenSet {N : ℕ} {ι : Type*} (G : ι → Matrix (Fin N) (Fin N) ℂ) :
    Set (Matrix (Fin N) (Fin N) ℂ) :=
  { X | StarGen G X }

lemma isUnitalStarSubalg_starGen {N : ℕ} {ι : Type*} (G : ι → Matrix (Fin N) (Fin N) ℂ) :
    IsUnitalStarSubalg (starGenSet G) where
  zero_mem := StarGen.zero
  one_mem := StarGen.one
  add_mem := StarGen.add
  sub_mem := StarGen.sub
  smul_mem := StarGen.smul
  mul_mem := StarGen.mul
  star_mem := StarGen.star

/-- Any matrix `Q` commuting with a family of Hermitian generators `{G_i}` automatically belongs
    to the commutant of the entire unital `*-`subalgebra `starGenSet G`! -/
lemma mem_starCommutant_starGen_of_hermitian {N : ℕ} {ι : Type*}
    (G : ι → Matrix (Fin N) (Fin N) ℂ) (hG : ∀ i : ι, (G i).IsHermitian)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hcomm : ∀ i : ι, Q * G i = G i * Q) :
    Q ∈ starCommutant (starGenSet G) := by
  have hboth : ∀ X, StarGen G X → (Q * X = X * Q ∧ Q * Xᴴ = Xᴴ * Q) := by
    intro X hX
    induction hX with
    | gen i =>
      refine ⟨hcomm i, ?_⟩
      rw [(hG i).eq]
      exact hcomm i
    | zero => simp
    | one => simp
    | add _ _ ihX ihY =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.add_mul, ihX.1, ihY.1]
      · rw [conjTranspose_add, Matrix.mul_add, Matrix.add_mul, ihX.2, ihY.2]
    | sub _ _ ihX ihY =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_sub, Matrix.sub_mul, ihX.1, ihY.1]
      · rw [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, ihX.2, ihY.2]
    | smul c _ ihX =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_smul, Matrix.smul_mul, ihX.1]
      · rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, ihX.2]
    | @mul X₁ Y₁ _ _ ihX ihY =>
      refine ⟨?_, ?_⟩
      · calc
          Q * (X₁ * Y₁) = (Q * X₁) * Y₁ := by simp [Matrix.mul_assoc]
          _ = (X₁ * Q) * Y₁ := by rw [ihX.1]
          _ = X₁ * (Q * Y₁) := by simp [Matrix.mul_assoc]
          _ = (X₁ * Y₁) * Q := by rw [ihY.1]; simp [Matrix.mul_assoc]
      · rw [conjTranspose_mul]
        calc
          Q * (Y₁ᴴ * X₁ᴴ) = (Q * Y₁ᴴ) * X₁ᴴ := by simp [Matrix.mul_assoc]
          _ = (Y₁ᴴ * Q) * X₁ᴴ := by rw [ihY.2]
          _ = Y₁ᴴ * (Q * X₁ᴴ) := by simp [Matrix.mul_assoc]
          _ = (Y₁ᴴ * X₁ᴴ) * Q := by rw [ihX.2]; simp [Matrix.mul_assoc]
    | star _ ihX =>
      rw [conjTranspose_conjTranspose]
      exact ⟨ihX.2, ihX.1⟩
  intro X hX
  exact (hboth X hX).1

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
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsUnitalStarSubalg.list_prod_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) (L : List (Matrix (Fin N) (Fin N) ℂ))
    (hL : ∀ X ∈ L, X ∈ 𝒜) :
    L.prod ∈ 𝒜 := by
  induction L with
  | nil => simpa using h𝒜.one_mem
  | cons hd tl ih =>
    rw [List.prod_cons]
    exact h𝒜.mul_mem (hL hd (List.mem_cons_self ..))
      (ih fun X hX => hL X (List.mem_cons_of_mem hd hX))

/-- Scalar Lagrange interpolation product over a list of nodes `L : List ℝ`. -/
def lagrangeListReal (L : List ℝ) (a x : ℝ) : ℝ :=
  (L.map fun b => (a - b)⁻¹ * (x - b)).prod

/-- Matrix Lagrange interpolation product over a list of nodes `L : List ℝ`. -/
def lagrangeListMat {d : ℕ} (L : List ℝ) (a : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (L.map fun b => (((a - b : ℝ)⁻¹ : ℂ) • (X - (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))).prod

lemma lagrangeListReal_self (L : List ℝ) (a : ℝ) (ha : a ∉ L) :
    lagrangeListReal L a a = 1 := by
  induction L with
  | nil => simp [lagrangeListReal]
  | cons b tl ih =>
    have hab : a ≠ b := fun h => ha (by simp [h])
    have hatl : a ∉ tl := fun h => ha (List.mem_cons_of_mem b h)
    simp only [lagrangeListReal, List.map_cons, List.prod_cons]
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_mul]
    exact ih hatl

lemma lagrangeListReal_eq_zero (L : List ℝ) (a x : ℝ) (hx : x ∈ L) :
    lagrangeListReal L a x = 0 := by
  induction L with
  | nil => cases hx
  | cons b tl ih =>
    change (a - b)⁻¹ * (x - b) * lagrangeListReal tl a x = 0
    rcases List.mem_cons.mp hx with rfl | htl
    · simp
    · rw [ih htl, mul_zero]

lemma unitary_diag_lagrangeListMat {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hUhU : Uᴴ * U = 1) (hUUh : U * Uᴴ = 1) (μ : Fin d → ℝ) (L : List ℝ) (a : ℝ) :
    lagrangeListMat L a (U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => ((lagrangeListReal L a (μ i) : ℝ) : ℂ)) * Uᴴ := by
  induction L with
  | nil =>
    simp only [lagrangeListMat, lagrangeListReal, List.map_nil, List.prod_nil,
      Complex.ofReal_one, diagonal_one, Matrix.mul_one, hUUh]
  | cons b tl ih =>
    change (((a - b : ℝ)⁻¹ : ℂ) •
        (U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ - (b : ℂ) • 1)) *
      lagrangeListMat tl a (U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i =>
        ((((a - b)⁻¹ * (μ i - b)) * lagrangeListReal tl a (μ i) : ℝ) : ℂ)) * Uᴴ
    rw [ih]
    have hb1 : (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ : Fin d => (b : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin d => (b : ℂ)) = (b : ℂ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh]
    rw [hb1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    let D₁ := (((a - b : ℝ)⁻¹ : ℂ) •
      (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) - Matrix.diagonal (fun _ : Fin d => (b : ℂ))))
    let D₂ := Matrix.diagonal (fun i => ((lagrangeListReal tl a (μ i) : ℝ) : ℂ))
    change (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = _
    have hassoc : (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = U * (D₁ * (Uᴴ * U) * D₂) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hUhU, Matrix.mul_one]
    congr 2
    ext i j
    dsimp [D₁, D₂]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv]
      · intro k _ hki
        simp [diagonal_apply_ne _ (Ne.symm hki)]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    · simp only [diagonal_apply_ne _ hij, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik
        have hkj : i ≠ j := hij
        simp [diagonal_apply_ne _ hkj]
      · simp [diagonal_apply_ne _ hik]

/-- Master spectral closure theorem: for any Hermitian `H ∈ 𝒜` and ANY `f : ℝ → ℝ`,
    `matCFC hH f ∈ 𝒜`. -/
theorem IsUnitalStarSubalg.spectral_fun_mem {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH_mem : H ∈ 𝒜) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    matCFC hH f ∈ 𝒜 := by
  classical
  let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  let μ : Fin N → ℝ := hH.eigenvalues
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hH
  have hUUh : U * Uᴴ = 1 := eigenvectorUnitary_mul_conj hH
  have hspec : H = U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ :=
    (spectral_decomp hH).symm
  let S : Finset ℝ := Finset.univ.image μ
  let nodeList : ℝ → List ℝ := fun a => (S.erase a).toList
  have heq : matCFC hH f =
      ∑ a ∈ S, ((f a : ℂ) • lagrangeListMat (nodeList a) a H) := by
    conv_rhs =>
      arg 2
      ext a
      rw [hspec, unitary_diag_lagrangeListMat hUhU hUUh μ (nodeList a) a,
          ← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    unfold matCFC
    congr 2
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hμi : μ i ∈ S := Finset.mem_image_of_mem μ (Finset.mem_univ i)
      rw [Finset.sum_eq_single (μ i)]
      · have hnot : μ i ∉ nodeList (μ i) := by
          dsimp [nodeList]; rw [Finset.mem_toList]; exact Finset.notMem_erase _ _
        rw [lagrangeListReal_self _ _ hnot, Complex.ofReal_one, mul_one]
      · intro a _ hne
        have hmem : μ i ∈ nodeList a := by
          dsimp [nodeList]; rw [Finset.mem_toList]
          exact Finset.mem_erase.mpr ⟨hne.symm, hμi⟩
        rw [lagrangeListReal_eq_zero _ _ _ hmem, Complex.ofReal_zero, mul_zero]
      · intro hnot; exact False.elim (hnot hμi)
    · simp [Matrix.smul_apply, diagonal_apply_ne _ hij]
  rw [heq]
  refine h𝒜.sum_mem S _ fun a _ => h𝒜.smul_mem _ ?_
  unfold lagrangeListMat
  refine h𝒜.list_prod_mem _ fun M hM => ?_
  rcases List.mem_map.mp hM with ⟨b, _, rfl⟩
  exact h𝒜.smul_mem _ (h𝒜.sub_mem hH_mem (h𝒜.smul_mem _ h𝒜.one_mem))

/-! ## 2. Orthogonal Projections, Integer Rank, Minimal Projections, and Corner Scalars -/

lemma IsOrthProj.eigenvalue_zero_or_one {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsOrthProj P) (i : Fin N) :
    hP.1.eigenvalues i = 0 ∨ hP.1.eigenvalues i = 1 := by
  have hsq : matCFC hP.1 (fun x => x * x - x) = 0 := by
    rw [← matCFC_sub, ← matCFC_mul, matCFC_id, hP.2, sub_self]
  let U : Matrix (Fin N) (Fin N) ℂ := hP.1.eigenvectorUnitary
  let D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal
      (fun k => (((hP.1.eigenvalues k * hP.1.eigenvalues k - hP.1.eigenvalues k) : ℝ) : ℂ))
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hP.1
  have hdiag0 : D = 0 := by
    have h1 := congrArg (fun M => Uᴴ * M * U) hsq
    simp only [matCFC, Matrix.mul_zero, Matrix.zero_mul] at h1
    change Uᴴ * (U * D * Uᴴ) * U = 0 at h1
    have h2 : Uᴴ * (U * D * Uᴴ) * U = D := by
      calc
        Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    exact h2.symm.trans h1
  have hii := congrArg (fun M => (M i i).re) hdiag0
  simp only [D, diagonal_apply_eq, Complex.ofReal_re, Matrix.zero_apply, Complex.zero_re] at hii
  have hroot : hP.1.eigenvalues i * (hP.1.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hroot with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Exact integer rank of an orthogonal projection `P`: count of unit eigenvalues. -/
def orthProjRank {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : IsOrthProj P) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => hP.1.eigenvalues i = 1)).card

lemma IsOrthProj.trace_eq_rank {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    Matrix.trace P = (orthProjRank P hP : ℂ) := by
  conv_lhs => rw [← matCFC_id hP.1]
  rw [matCFC_trace]
  simp only [orthProjRank, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hP.eigenvalue_zero_or_one i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma IsOrthProj.trace_re_eq_rank {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    (Matrix.trace P).re = (orthProjRank P hP : ℝ) := by
  rw [hP.trace_eq_rank]
  simp

lemma IsOrthProj.rank_eq_zero_iff {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    orthProjRank P hP = 0 ↔ P = 0 := by
  constructor
  · intro h0
    have htr : (Matrix.trace P).re = 0 := by rw [hP.trace_re_eq_rank, h0, Nat.cast_zero]
    exact eq_zero_of_isPSD_trace_re_zero hP.isPSD htr
  · intro hP0
    have htr0 : (Matrix.trace P).re = 0 := by rw [hP0, trace_zero, Complex.zero_re]
    rw [hP.trace_re_eq_rank] at htr0
    exact Nat.cast_eq_zero.mp htr0

lemma IsOrthProj.rank_pos_of_ne_zero {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsOrthProj P) (hP0 : P ≠ 0) : 0 < orthProjRank P hP :=
  Nat.pos_of_ne_zero fun hz => hP0 (hP.rank_eq_zero_iff.mp hz)

/-- Explicit `N × rk` isometric range basis `E` of an orthogonal projection `P`,
    satisfying `Eᴴ * E = 1`, `E * Eᴴ = P`, and `P * E = E`. -/
def orthProjRangeIsometry {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    Matrix (Fin N) (Fin (orthProjRank P hP)) ℂ :=
  let S₁ := Finset.univ.filter (fun i : Fin N => hP.1.eigenvalues i = 1)
  let e : Fin (orthProjRank P hP) ≃ { i : Fin N // i ∈ S₁ } :=
    (Fintype.equivFinOfCardEq (by simp [S₁, Fintype.card_subtype, orthProjRank])).symm
  let U : Matrix (Fin N) (Fin N) ℂ := hP.1.eigenvectorUnitary
  Matrix.of fun i α => U i (e α).1

lemma orthProjRangeIsometry_props {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsOrthProj P) :
    let E := orthProjRangeIsometry hP
    Eᴴ * E = 1 ∧ E * Eᴴ = P ∧ P * E = E := by
  let S₁ := Finset.univ.filter (fun i : Fin N => hP.1.eigenvalues i = 1)
  let e : Fin (orthProjRank P hP) ≃ { i : Fin N // i ∈ S₁ } :=
    (Fintype.equivFinOfCardEq (by simp [S₁, Fintype.card_subtype, orthProjRank])).symm
  let U : Matrix (Fin N) (Fin N) ℂ := hP.1.eigenvectorUnitary
  let E : Matrix (Fin N) (Fin (orthProjRank P hP)) ℂ := Matrix.of fun i α => U i (e α).1
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hP.1
  have hEhE : Eᴴ * E = 1 := by
    ext α β
    have h1 := congrFun (congrFun hUhU (e α).1) (e β).1
    simp only [E, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply] at h1 ⊢
    rw [h1]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · have hne : (e α).1 ≠ (e β).1 := fun h => hαβ (e.injective (Subtype.ext h))
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hαβ]
  have hEEh : E * Eᴴ = P := by
    conv_rhs => rw [← spectral_decomp hP.1]
    ext i j
    have hrhs_entry : ((U * Matrix.diagonal (fun k => ((hP.1.eigenvalues k : ℝ) : ℂ))) * Uᴴ) i j =
        ∑ k : Fin N, U i k * ((hP.1.eigenvalues k : ℝ) : ℂ) * star (U j k) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [conjTranspose_apply]
    change (E * Eᴴ) i j = ((U * Matrix.diagonal (fun k => ((hP.1.eigenvalues k : ℝ) : ℂ))) * Uᴴ) i j
    rw [hrhs_entry]
    simp only [E, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    have hsum_sub : (∑ α : Fin (orthProjRank P hP), U i (e α).1 * star (U j (e α).1)) =
        ∑ x : { k : Fin N // k ∈ S₁ }, U i x.1 * star (U j x.1) :=
      e.sum_comp (fun x : { k : Fin N // k ∈ S₁ } => U i x.1 * star (U j x.1))
    rw [hsum_sub]
    have hsub_eq : (∑ x : { k : Fin N // k ∈ S₁ }, U i x.1 * star (U j x.1)) =
        ∑ k ∈ S₁, U i k * star (U j k) :=
      Finset.sum_coe_sort S₁ (fun k => U i k * star (U j k))
    rw [hsub_eq]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ S₁)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : hP.1.eigenvalues k = 1 := (Finset.mem_filter.mp hk).2
      rw [hk1, Complex.ofReal_one, mul_one]
    · intro k _ hk_not
      have hk0 : hP.1.eigenvalues k = 0 := by
        rcases hP.eigenvalue_zero_or_one k with h0 | h1
        · exact h0
        · exact False.elim (hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
      rw [hk0, Complex.ofReal_zero, mul_zero, zero_mul]
  have hPE : P * E = E := by
    calc
      P * E = (E * Eᴴ) * E := by rw [hEEh]
      _ = E * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
      _ = E := by rw [hEhE, Matrix.mul_one]
  exact ⟨hEhE, hEEh, hPE⟩

/-- Orthogonal projection belonging to `𝒜`. -/
def IsProjIn {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ))
    (P : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  P ∈ 𝒜 ∧ IsOrthProj P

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
        (∀ p ∈ L, IsMinProjIn 𝒜 p ∧ P * p = p ∧ p * P = p) ∧
        L.Pairwise (fun p q => p * q = 0 ∧ q * p = 0) ∧
        L.sum = P := by
  intro rk
  induction rk with
  | zero =>
    intro P hP hrk
    have h0 : P = 0 := hP.2.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hrk)
    refine ⟨[], by simp, List.Pairwise.nil, by simp [h0]⟩
  | succ rk ih =>
    intro P hP hrk
    by_cases hP0 : P = 0
    · refine ⟨[], by simp, List.Pairwise.nil, by simp [hP0]⟩
    · by_cases hmin : IsMinProjIn 𝒜 P
      · refine ⟨[P], ?_, by simp, by simp⟩
        intro p hp; rcases List.mem_singleton.mp hp with rfl
        exact ⟨hmin, hP.2.2, hP.2.2⟩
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
        have hPr : P * r = r := by
          dsimp [r]; rw [Matrix.mul_sub, hP.2.2, hPq]
        have hrP : r * P = r := by
          dsimp [r]; rw [Matrix.sub_mul, hP.2.2, hqP]
        have hrk_sum : orthProjRank P hP.2 = orthProjRank q hq.2 + orthProjRank r hr_proj.2 := by
          have hPeq : P = q + r := by dsimp [r]; abel
          have htr : (Matrix.trace P).re = (Matrix.trace q).re + (Matrix.trace r).re := by
            conv_lhs => rw [hPeq]
            rw [trace_add, Complex.add_re]
          rw [hP.2.trace_re_eq_rank, hq.2.trace_re_eq_rank, hr_proj.2.trace_re_eq_rank] at htr
          exact_mod_cast htr
        have hq_pos : 0 < orthProjRank q hq.2 := hq.2.rank_pos_of_ne_zero hq0
        have hr_pos : 0 < orthProjRank r hr_proj.2 := hr_proj.2.rank_pos_of_ne_zero hr0
        rcases ih q hq (by omega) with ⟨L₁, hmin₁, hpw₁, hsum₁⟩
        rcases ih r hr_proj (by omega) with ⟨L₂, hmin₂, hpw₂, hsum₂⟩
        refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · rcases hmin₁ p h1 with ⟨hm, hqp, hpq⟩
            refine ⟨hm, ?_, ?_⟩
            · calc P * p = P * (q * p) := by rw [hqp]
                _ = (P * q) * p := by simp [Matrix.mul_assoc]
                _ = p := by rw [hPq, hqp]
            · calc p * P = (p * q) * P := by rw [hpq]
                _ = p * (q * P) := by simp [Matrix.mul_assoc]
                _ = p := by rw [hqP, hpq]
          · rcases hmin₂ p h2 with ⟨hm, hrp, hpr⟩
            refine ⟨hm, ?_, ?_⟩
            · calc P * p = P * (r * p) := by rw [hrp]
                _ = (P * r) * p := by simp [Matrix.mul_assoc]
                _ = p := by rw [hPr, hrp]
            · calc p * P = (p * r) * P := by rw [hpr]
                _ = p * (r * P) := by simp [Matrix.mul_assoc]
                _ = p := by rw [hrP, hpr]
        · rw [List.pairwise_append]
          refine ⟨hpw₁, hpw₂, fun p₁ hp₁ p₂ hp₂ => ⟨?_, ?_⟩⟩
          · rw [← (hmin₁ p₁ hp₁).2.2, ← (hmin₂ p₂ hp₂).2.1]
            calc (p₁ * q) * (r * p₂) = p₁ * (q * r) * p₂ := by simp [Matrix.mul_assoc]
              _ = 0 := by rw [hqr]; simp
          · rw [← (hmin₂ p₂ hp₂).2.2, ← (hmin₁ p₁ hp₁).2.1]
            calc (p₂ * r) * (q * p₁) = p₂ * (r * q) * p₁ := by simp [Matrix.mul_assoc]
              _ = 0 := by rw [hrq]; simp
        · rw [List.sum_append, hsum₁, hsum₂]
          dsimp [r]; abel

lemma minProj_corner_hermitian_eq_smul {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {p : Matrix (Fin N) (Fin N) ℂ} (hp : IsMinProjIn 𝒜 p)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH_mem : H ∈ 𝒜) (hH : H.IsHermitian)
    (hpH : p * H = H) (hHp : H * p = H) :
    ∃ μ : ℝ, H = (μ : ℂ) • p := by
  by_cases hH0 : H = 0
  · exact ⟨0, by simp [hH0]⟩
  · have hex_ev : ∃ i₀ : Fin N, hH.eigenvalues i₀ ≠ 0 := by
      by_contra hall
      apply hH0
      rw [← spectral_decomp hH]
      have hd0 : Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have hi0 : hH.eigenvalues i = 0 := by by_contra hne; exact hall ⟨i, hne⟩
          simp [hi0]
        · simp [diagonal_apply_ne _ hij]
      rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
    rcases hex_ev with ⟨i₀, hμ0⟩
    let μ := hH.eigenvalues i₀
    let E : Matrix (Fin N) (Fin N) ℂ := matCFC hH (fun t => if t = μ then 1 else 0)
    have hE_mem : E ∈ 𝒜 := h𝒜.spectral_fun_mem hH_mem hH _
    have hE_proj : IsOrthProj E := by
      refine ⟨isHermitian_matCFC hH _, ?_⟩
      dsimp [E]
      rw [matCFC_mul]
      congr 1; ext t; by_cases ht : t = μ <;> simp [ht]
    have hE_ne0 : E ≠ 0 := by
      intro h0
      have htr : (Matrix.trace E).re = ∑ i : Fin N, (if hH.eigenvalues i = μ then (1 : ℝ) else 0) := by
        dsimp [E]
        rw [matCFC_trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
      have hpos : 0 < (Matrix.trace E).re := by
        rw [htr]
        exact Finset.sum_pos' (fun i _ => by split_ifs <;> norm_num)
          ⟨i₀, Finset.mem_univ i₀, by simp [μ]⟩
      rw [h0, trace_zero, Complex.zero_re] at hpos
      linarith
    let G : Matrix (Fin N) (Fin N) ℂ := matCFC hH (fun t => if t = μ then μ⁻¹ else 0)
    have hHG : H * G = E := by
      have h1 : H * G = matCFC hH (fun t => t) * G := by rw [matCFC_id]
      rw [h1]
      dsimp [G, E]
      rw [matCFC_mul]
      congr 1; ext t
      by_cases ht : t = μ
      · subst ht; simp only [↓reduceIte]; exact mul_inv_cancel₀ hμ0
      · simp only [ht, ↓reduceIte, mul_zero]
    have hpE : p * E = E := by rw [← hHG, ← Matrix.mul_assoc, hpH]
    have hEp : E = p := hp.2.2 E ⟨hE_mem, hE_proj⟩ hE_ne0 hpE
    have hHE : H * E = (μ : ℂ) • E := by
      have h1 : H * E = matCFC hH (fun t => t) * E := by rw [matCFC_id]
      rw [h1]
      dsimp [E]
      rw [matCFC_mul]
      unfold matCFC
      conv_rhs => rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.smul_apply]
        by_cases hi : hH.eigenvalues i = μ
        · simp [hi]
        · simp [hi]
      · simp [diagonal_apply_ne _ hij]
    rw [hEp, hHp] at hHE
    exact ⟨μ, hHE⟩

/-- **Corner Scalar Theorem**: for any minimal projection `p ∈ 𝒜` and ANY `M ∈ 𝒜`,
    `p * M * p = (Tr(p * M * p) / Tr(p)) • p`. -/
theorem minProj_corner_eq_smul {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    (h𝒜 : IsUnitalStarSubalg 𝒜) {p : Matrix (Fin N) (Fin N) ℂ} (hp : IsMinProjIn 𝒜 p)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ 𝒜) :
    p * M * p = (Matrix.trace (p * M * p) / Matrix.trace p) • p := by
  let Y := p * M * p
  have hY_mem : Y ∈ 𝒜 := h𝒜.mul_mem (h𝒜.mul_mem hp.1.1 hM) hp.1.1
  have hpY : p * Y = Y := by dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.1.2.2]
  have hYp : Y * p = Y := by dsimp [Y]; rw [Matrix.mul_assoc, hp.1.2.2]
  have hpYH : p * Yᴴ = Yᴴ := by
    have h := congrArg Matrix.conjTranspose hYp
    rw [conjTranspose_mul, hp.1.2.1.eq] at h; exact h
  have hYHp : Yᴴ * p = Yᴴ := by
    have h := congrArg Matrix.conjTranspose hpY
    rw [conjTranspose_mul, hp.1.2.1.eq] at h; exact h
  let H₁ : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (Y + Yᴴ)
  let H₂ : Matrix (Fin N) (Fin N) ℂ := (-Complex.I / 2) • (Y - Yᴴ)
  have hH₁_mem : H₁ ∈ 𝒜 := h𝒜.smul_mem _ (h𝒜.add_mem hY_mem (h𝒜.star_mem hY_mem))
  have hH₂_mem : H₂ ∈ 𝒜 := h𝒜.smul_mem _ (h𝒜.sub_mem hY_mem (h𝒜.star_mem hY_mem))
  have hH₁_H : H₁.IsHermitian := by
    dsimp [H₁]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    simp [add_comm]
  have hH₂_H : H₂.IsHermitian := by
    dsimp [H₂]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_div₀, star_neg, RCLike.star_def, map_ofNat, Complex.conj_I]
    ring
  have hpH₁ : p * H₁ = H₁ := by dsimp [H₁]; rw [Matrix.mul_smul, Matrix.mul_add, hpY, hpYH]
  have hH₁p : H₁ * p = H₁ := by dsimp [H₁]; rw [Matrix.smul_mul, Matrix.add_mul, hYp, hYHp]
  have hpH₂ : p * H₂ = H₂ := by dsimp [H₂]; rw [Matrix.mul_smul, Matrix.mul_sub, hpY, hpYH]
  have hH₂p : H₂ * p = H₂ := by dsimp [H₂]; rw [Matrix.smul_mul, Matrix.sub_mul, hYp, hYHp]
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
    push_cast; ring
  let c : ℂ := (μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)
  have hYc : Y = c • p := by rw [hY_decomp, hμ₁, hμ₂, smul_smul, ← add_smul]
  have htrp_ne : Matrix.trace p ≠ 0 := by
    intro h0
    have hpos := hp.1.2.rank_pos_of_ne_zero hp.2.1
    have hre := hp.1.2.trace_re_eq_rank
    rw [h0, Complex.zero_re] at hre
    have hz : orthProjRank p hp.1.2 = 0 := Nat.cast_eq_zero.mp hre.symm
    omega
  have hc_eq : Matrix.trace Y / Matrix.trace p = c := by
    rw [hYc, trace_smul, smul_eq_mul, mul_div_cancel_right₀ _ htrp_ne]
  dsimp [Y] at hYc hc_eq ⊢
  rw [hc_eq, hYc]

/-! ## 3. Matrix-Unit Partial Isometries & Minimal Central Decomposition -/

/-- Complete minimal-projection and partial-isometry decomposition of a unital `*-`subalgebra. -/
structure StarSubalgSkeleton {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)) where
  m : ℕ
  hm_pos : 0 < m
  p : Fin m → Matrix (Fin N) (Fin N) ℂ
  p_min : ∀ r : Fin m, IsMinProjIn 𝒜 (p r)
  p_mul : ∀ r s : Fin m, p r * p s = if r = s then p r else 0
  p_sum : ∑ r : Fin m, p r = 1
  rep : Fin m → Fin m
  rep_idem : ∀ r : Fin m, rep (rep r) = rep r
  block_zero : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
    ∀ r s : Fin m, rep r ≠ rep s → p r * X * p s = 0
  v : Fin m → Matrix (Fin N) (Fin N) ℂ
  v_mem : ∀ r : Fin m, v r ∈ 𝒜
  p_v : ∀ r : Fin m, p r * v r = v r
  v_p : ∀ r : Fin m, v r * p (rep r) = v r
  vH_v : ∀ r : Fin m, (v r)ᴴ * v r = p (rep r)
  v_vH : ∀ r : Fin m, v r * (v r)ᴴ = p r

lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] :
    ∀ L : List α, L.sum = ∑ r : Fin L.length, L.get r
  | [] => by simp
  | hd :: tl => by
    symm
    change (∑ r : Fin (tl.length + 1), (hd :: tl).get r) = hd + tl.sum
    rw [Fin.sum_univ_succ]
    change hd + (∑ r : Fin tl.length, tl.get r) = hd + tl.sum
    rw [list_sum_eq_fin_sum tl]

theorem exists_starSubalgSkeleton {N : ℕ} (hN : 0 < N)
    {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)} (h𝒜 : IsUnitalStarSubalg 𝒜) :
    Nonempty (StarSubalgSkeleton 𝒜) := by
  classical
  have h1_proj : IsProjIn 𝒜 (1 : Matrix (Fin N) (Fin N) ℂ) :=
    ⟨h𝒜.one_mem, isOrthProj_one N⟩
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
  have hp_min : ∀ r : Fin m, IsMinProjIn 𝒜 (p r) := fun r => (hL_min _ (List.get_mem L r)).1
  have hp_mul : ∀ r s : Fin m, p r * p s = if r = s then p r else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; simp [(hp_min r).1.2.2]
    · simp only [hrs, ↓reduceIte]
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · exact (List.pairwise_iff_get.mp hL_pw r s hlt).1
      · exact (List.pairwise_iff_get.mp hL_pw s r hgt).2
  have hp_sum : ∑ r : Fin m, p r = 1 := by
    rw [← hL_sum, list_sum_eq_fin_sum L]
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
        have hA0 : A = 0 :=
          eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one N)
            (by rw [Matrix.one_mul]; linarith)
        exact hne₁ hA0
      have htrA_ne : Matrix.trace (Aᴴ * A) ≠ 0 := fun h0 => by
        rw [h0, Complex.zero_re] at htrA_pos; linarith
      have htrps_ne : Matrix.trace (p s) ≠ 0 := fun h0 => by
        have hpos := (hp_min s).1.2.rank_pos_of_ne_zero (hp_min s).2.1
        have hrk := (hp_min s).1.2.trace_re_eq_rank
        rw [h0, Complex.zero_re] at hrk
        have hz : orthProjRank (p s) (hp_min s).1.2 = 0 := Nat.cast_eq_zero.mp hrk.symm
        omega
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
              rw [Matrix.mul_smul, Matrix.smul_mul]; simp [Matrix.mul_assoc]
        _ = c • (Bᴴ * B) := by
              have hpsB : p s * B = B := by
                dsimp [B]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hp_min s).1.2.2]
              rw [hpsB]
    rw [hAB, conjTranspose_zero, Matrix.zero_mul] at hBB
    have hBHB0 : Bᴴ * B = 0 := by
      rcases smul_eq_zero.mp hBB.symm with hc0 | hb0
      · exact False.elim (hc_ne hc0)
      · exact hb0
    exact hne₂ (eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one N)
      (by rw [Matrix.one_mul, hBHB0, trace_zero, Complex.zero_re]))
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
      dsimp [rep]; congr 1
  have hrep_idem : ∀ r, rep (rep r) = rep r := fun r =>
    (hrep_eq_iff (rep r) r).mpr (hrel_symm (hrel_rep r))
  have hblock_zero : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      ∀ r s : Fin m, rep r ≠ rep s → p r * X * p s = 0 := by
    intro X hX r s hne
    by_contra hnz
    exact hne ((hrep_eq_iff r s).mpr ⟨X, hX, hnz⟩)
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
      exact Nat.cast_pos.mpr ((hp_min (rep r)).1.2.rank_pos_of_ne_zero (hp_min (rep r)).2.1)
    have htr_A_pos : 0 < (Matrix.trace (Aᴴ * A)).re := by
      by_contra hnp
      exact hne (eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one N)
        (by rw [Matrix.one_mul]; linarith))
    let α : ℝ := (Matrix.trace (Aᴴ * A)).re / (Matrix.trace (p (rep r))).re
    have hα_pos : 0 < α := div_pos htr_A_pos htr_p_pos
    have hc_eq_α : Matrix.trace (Aᴴ * A) / Matrix.trace (p (rep r)) = (α : ℂ) := by
      have h1 : Matrix.trace (Aᴴ * A) = ((Matrix.trace (Aᴴ * A)).re : ℂ) := by
        apply Complex.ext <;> simp [isHermitian_trace_im_zero (isPSD_conjTranspose_mul A).1]
      have h2 : Matrix.trace (p (rep r)) = ((Matrix.trace (p (rep r))).re : ℂ) := by
        apply Complex.ext <;> simp [isHermitian_trace_im_zero (hp_min (rep r)).1.2.1]
      rw [h1, h2, ← Complex.ofReal_div]
    rw [hc_eq_α] at hcorner
    let s_inv : ℂ := ((Real.sqrt α)⁻¹ : ℝ)
    let vr : Matrix (Fin N) (Fin N) ℂ := s_inv • A
    have hvr_mem : vr ∈ 𝒜 := h𝒜.smul_mem _ hA_mem
    have hp_vr : p r * vr = vr := by
      dsimp [vr, A]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hp_min r).1.2.2]
    have hvr_p : vr * p (rep r) = vr := by
      dsimp [vr, A]
      rw [Matrix.smul_mul, Matrix.mul_assoc, (hp_min (rep r)).1.2.2]
    have hvrH_vr : vrᴴ * vr = p (rep r) := by
      have hconj_s : vrᴴ = s_inv • Aᴴ := by
        dsimp [vr, s_inv]
        rw [conjTranspose_smul]
        simp
      have hs2 : (s_inv * s_inv) * (α : ℂ) = 1 := by
        dsimp [s_inv]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (le_of_lt hα_pos), inv_mul_cancel₀ (ne_of_gt hα_pos),
          Complex.ofReal_one]
      calc
        vrᴴ * vr = (s_inv • Aᴴ) * (s_inv • A) := by rw [hconj_s]
        _ = (s_inv * s_inv) • (Aᴴ * A) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ((s_inv * s_inv) * (α : ℂ)) • p (rep r) := by rw [hcorner, smul_smul]
        _ = p (rep r) := by rw [hs2, one_smul]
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
      have hpq : p r * q = q := by dsimp [q]; rw [← Matrix.mul_assoc, hp_vr]
      exact (hp_min r).2.2 q hq_proj hq_ne hpq
    exact ⟨vr, hvr_mem, hp_vr, hvr_p, hvrH_vr, hvr_vrH⟩
  choose v hv_mem hp_v hv_p hvH_v hv_vH using hex_v
  exact ⟨{
    m := m
    hm_pos := hm_pos
    p := p
    p_min := hp_min
    p_mul := hp_mul
    p_sum := hp_sum
    rep := rep
    rep_idem := hrep_idem
    block_zero := hblock_zero
    v := v
    v_mem := hv_mem
    p_v := hp_v
    v_p := hv_p
    vH_v := hvH_v
    v_vH := hv_vH
  }⟩

/-- **First-Principles Minimal Central Projection & Commutant Trace Factorization Theorem**:
    Every unital `*-`subalgebra `𝒜 ⊆ M_N(ℂ)` (`N > 0`) admits a resolution of the identity
    into nonzero pairwise orthogonal central projections `P_0, ..., P_{m_z - 1} ∈ 𝒜 ∩ 𝒜'`
    such that for EVERY `B ∈ 𝒜` and EVERY commutant element `Q ∈ 𝒜'`,
    `Tr(P_j * Q * B) = Tr(P_j * B) * Tr(P_j * Q) / Tr(P_j)`. -/
theorem exists_minimal_central_projections {N : ℕ} (hN : 0 < N)
    {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)} (h𝒜 : IsUnitalStarSubalg 𝒜) :
    ∃ (m_z : ℕ) (_ : 0 < m_z) (P : Fin m_z → Matrix (Fin N) (Fin N) ℂ),
      (∀ j : Fin m_z, P j ∈ 𝒜 ∧ P j ∈ starCommutant 𝒜) ∧
      (∀ j : Fin m_z, IsOrthProj (P j) ∧ P j ≠ 0) ∧
      (∀ j j' : Fin m_z, j ≠ j' → P j * P j' = 0) ∧
      (∑ j : Fin m_z, P j = 1) ∧
      (∀ (j : Fin m_z) {B : Matrix (Fin N) (Fin N) ℂ}, B ∈ 𝒜 →
        ∀ {Q : Matrix (Fin N) (Fin N) ℂ}, Q ∈ starCommutant 𝒜 →
          Matrix.trace (P j * Q * B) =
            (Matrix.trace (P j * B) * Matrix.trace (P j * Q)) / Matrix.trace (P j)) := by
  classical
  rcases exists_starSubalgSkeleton hN h𝒜 with ⟨sk⟩
  let Reps : Finset (Fin sk.m) := Finset.univ.image sk.rep
  have hReps_ne : Reps.Nonempty :=
    ⟨sk.rep ⟨0, sk.hm_pos⟩, Finset.mem_image_of_mem sk.rep (Finset.mem_univ _)⟩
  let m_z : ℕ := Reps.card
  have hmz_pos : 0 < m_z := Finset.card_pos.mpr hReps_ne
  let e_z : Fin m_z ≃ { c : Fin sk.m // c ∈ Reps } :=
    (Fintype.equivFinOfCardEq (by simp [m_z, Fintype.card_subtype])).symm
  let fiber : Fin m_z → Finset (Fin sk.m) :=
    fun j => Finset.univ.filter (fun r : Fin sk.m => sk.rep r = (e_z j).1)
  have hrep_in_fiber : ∀ j : Fin m_z, (e_z j).1 ∈ fiber j := by
    intro j
    rcases Finset.mem_image.mp (e_z j).2 with ⟨r₀, _, hr₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hr₀, sk.rep_idem r₀]
  let P : Fin m_z → Matrix (Fin N) (Fin N) ℂ := fun j => ∑ r ∈ fiber j, sk.p r
  have hP_mem : ∀ j : Fin m_z, P j ∈ 𝒜 := fun j =>
    h𝒜.sum_mem _ _ fun r _ => (sk.p_min r).1.1
  have hP_comm : ∀ j : Fin m_z, P j ∈ starCommutant 𝒜 := by
    intro j X hX
    dsimp [P]
    rw [Matrix.sum_mul, Matrix.mul_sum]
    have hL : (∑ r ∈ fiber j, sk.p r * X) =
        ∑ r ∈ fiber j, ∑ s ∈ fiber j, sk.p r * X * sk.p s := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : sk.rep r = (e_z j).1 := (Finset.mem_filter.mp hr).2
      conv_lhs => rw [← Matrix.mul_one (sk.p r * X), ← sk.p_sum, Matrix.mul_sum]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not => ?_
      exact sk.block_zero hX r s fun hrs =>
        hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs.symm.trans hrc⟩)
    have hR : (∑ s ∈ fiber j, X * sk.p s) =
        ∑ r ∈ fiber j, ∑ s ∈ fiber j, sk.p r * X * sk.p s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsc : sk.rep s = (e_z j).1 := (Finset.mem_filter.mp hs).2
      conv_lhs => rw [← Matrix.one_mul (X * sk.p s), ← sk.p_sum, Matrix.sum_mul]
      simp_rw [← Matrix.mul_assoc]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
      exact sk.block_zero hX r s fun hrs =>
        hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrs.trans hsc⟩)
    rw [hL, hR]
  have hP_orth : ∀ j : Fin m_z, IsOrthProj (P j) := by
    intro j
    refine ⟨?_, ?_⟩
    · dsimp [P]; rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun r _ => (sk.p_min r).1.2.1.eq
    · dsimp [P]; rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single r]
      · exact (sk.p_min r).1.2.2
      · intro s _ hsr
        rw [sk.p_mul r s]
        have hne : r ≠ s := Ne.symm hsr
        simp [hne]
      · intro hnot; exact False.elim (hnot hr)
  have hP_ne0 : ∀ j : Fin m_z, P j ≠ 0 := by
    intro j h0
    let c := (e_z j).1
    have hc_mem : c ∈ fiber j := hrep_in_fiber j
    have hmul := congrArg (fun M => sk.p c * M) h0
    dsimp [P] at hmul
    rw [Matrix.mul_zero, Matrix.mul_sum, Finset.sum_eq_single c] at hmul
    · rw [(sk.p_min c).1.2.2] at hmul
      exact (sk.p_min c).2.1 hmul
    · intro r _ hrc
      rw [sk.p_mul c r]
      have hne : c ≠ r := Ne.symm hrc
      simp [hne]
    · intro hnot; exact False.elim (hnot hc_mem)
  have hP_disj : ∀ j j' : Fin m_z, j ≠ j' → P j * P j' = 0 := by
    intro j j' hne
    dsimp [P]
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hrs : r ≠ s := by
      intro h
      subst h
      have heq_c : (e_z j).1 = (e_z j').1 :=
        (Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hs).2
      exact hne (e_z.injective (Subtype.ext heq_c))
    rw [sk.p_mul r s]
    simp [hrs]
  have hP_sum : ∑ j : Fin m_z, P j = 1 := by
    dsimp [P]
    rw [← Finset.sum_biUnion]
    · have hbu : Finset.univ.biUnion fiber = Finset.univ := by
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fiber,
          Finset.mem_filter]
        have hmemR : sk.rep r ∈ Reps := Finset.mem_image_of_mem sk.rep (Finset.mem_univ r)
        exact ⟨e_z.symm ⟨sk.rep r, hmemR⟩, by simp⟩
      rw [hbu, sk.p_sum]
    · intro j₁ _ j₂ _ hne s hs₁ hs₂ x hx
      have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
      exact False.elim (hne (e_z.injective (Subtype.ext (h1.symm.trans h2))))
  have htrace_factor : ∀ (j : Fin m_z) {B : Matrix (Fin N) (Fin N) ℂ}, B ∈ 𝒜 →
      ∀ {Q : Matrix (Fin N) (Fin N) ℂ}, Q ∈ starCommutant 𝒜 →
        Matrix.trace (P j * Q * B) =
          (Matrix.trace (P j * B) * Matrix.trace (P j * Q)) / Matrix.trace (P j) := by
    intro j B hB Q hQ
    let c := (e_z j).1
    have htr_pc_ne : Matrix.trace (sk.p c) ≠ 0 := by
      intro h0
      have hpos := (sk.p_min c).1.2.rank_pos_of_ne_zero (sk.p_min c).2.1
      have hrk := (sk.p_min c).1.2.trace_re_eq_rank
      rw [h0, Complex.zero_re] at hrk
      have hz : orthProjRank (sk.p c) (sk.p_min c).1.2 = 0 := Nat.cast_eq_zero.mp hrk.symm
      omega
    -- Key per-projection formula: for `r ∈ fiber j` (`sk.rep r = c`),
    -- `Tr(p_r * Q * B) = (Tr(p_r * B) / Tr(p_c)) * Tr(Q * p_c)`!
    have hterm_r : ∀ r ∈ fiber j,
        ∀ {B' : Matrix (Fin N) (Fin N) ℂ}, B' ∈ 𝒜 →
          Matrix.trace (sk.p r * Q * B') =
            (Matrix.trace (sk.p r * B') / Matrix.trace (sk.p c)) * Matrix.trace (Q * sk.p c) := by
      intro r hr B' hB'
      have hrc : sk.rep r = c := (Finset.mem_filter.mp hr).2
      have hvrH_mem : (sk.v r)ᴴ ∈ 𝒜 := h𝒜.star_mem (sk.v_mem r)
      have hQ_vrH : (sk.v r)ᴴ * Q = Q * (sk.v r)ᴴ := (hQ _ hvrH_mem).symm
      have hstep1 : Matrix.trace (sk.p r * Q * B') =
          Matrix.trace (Q * ((sk.v r)ᴴ * B' * sk.v r)) := by
        rw [← sk.v_vH r]
        calc
          Matrix.trace ((sk.v r * (sk.v r)ᴴ) * Q * B')
              = Matrix.trace (sk.v r * ((sk.v r)ᴴ * Q) * B') := by simp [Matrix.mul_assoc]
          _ = Matrix.trace (sk.v r * ((Q * (sk.v r)ᴴ) * B')) := by
                rw [hQ_vrH]; simp [Matrix.mul_assoc]
          _ = Matrix.trace (((Q * (sk.v r)ᴴ) * B') * sk.v r) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Q * ((sk.v r)ᴴ * B' * sk.v r)) := by simp [Matrix.mul_assoc]
      have hvrBvr_mem : (sk.v r)ᴴ * B' * sk.v r ∈ 𝒜 :=
        h𝒜.mul_mem (h𝒜.mul_mem hvrH_mem hB') (sk.v_mem r)
      have hvrBvr_corner : (sk.v r)ᴴ * B' * sk.v r =
          sk.p c * ((sk.v r)ᴴ * B' * sk.v r) * sk.p c := by
        have hL : sk.p c * (sk.v r)ᴴ = (sk.v r)ᴴ := by
          have h := congrArg Matrix.conjTranspose (sk.v_p r)
          rw [conjTranspose_mul, (sk.p_min (sk.rep r)).1.2.1.eq, hrc] at h
          exact h
        have hR : sk.v r * sk.p c = sk.v r := by rw [← hrc]; exact sk.v_p r
        calc
          (sk.v r)ᴴ * B' * sk.v r = (sk.p c * (sk.v r)ᴴ) * B' * (sk.v r * sk.p c) := by
            rw [hL, hR]
          _ = sk.p c * ((sk.v r)ᴴ * B' * sk.v r) * sk.p c := by simp [Matrix.mul_assoc]
      have hscalar := minProj_corner_eq_smul h𝒜 (sk.p_min c) hvrBvr_mem
      rw [← hvrBvr_corner] at hscalar
      have htr_vrB : Matrix.trace ((sk.v r)ᴴ * B' * sk.v r) = Matrix.trace (sk.p r * B') := by
        calc
          Matrix.trace ((sk.v r)ᴴ * B' * sk.v r)
              = Matrix.trace (((sk.v r)ᴴ * B') * sk.v r) := rfl
          _ = Matrix.trace (sk.v r * ((sk.v r)ᴴ * B')) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((sk.v r * (sk.v r)ᴴ) * B') := by simp [Matrix.mul_assoc]
          _ = Matrix.trace (sk.p r * B') := by rw [sk.v_vH r]
      rw [hstep1, hscalar, htr_vrB, Matrix.mul_smul, trace_smul, smul_eq_mul]
    have hsum_B : Matrix.trace (P j * Q * B) =
        (Matrix.trace (P j * B) / Matrix.trace (sk.p c)) * Matrix.trace (Q * sk.p c) := by
      dsimp [P]
      rw [Matrix.sum_mul, Matrix.sum_mul, trace_sum]
      rw [Finset.sum_congr rfl (fun r hr => hterm_r r hr hB)]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← trace_sum, ← Matrix.sum_mul]
    have hsum_1 : Matrix.trace (P j * Q) =
        (Matrix.trace (P j) / Matrix.trace (sk.p c)) * Matrix.trace (Q * sk.p c) := by
      have h := hterm_r
      have h1 : Matrix.trace (P j * Q * 1) =
          (Matrix.trace (P j * 1) / Matrix.trace (sk.p c)) * Matrix.trace (Q * sk.p c) := by
        dsimp [P]
        rw [Matrix.sum_mul, Matrix.sum_mul, trace_sum]
        rw [Finset.sum_congr rfl (fun r hr => hterm_r r hr h𝒜.one_mem)]
        rw [← Finset.sum_mul, ← Finset.sum_div, ← trace_sum, ← Matrix.sum_mul]
      simpa [Matrix.mul_one] using h1
    have htr_Pj_ne : Matrix.trace (P j) ≠ 0 := by
      intro h0
      have hpos := (hP_orth j).rank_pos_of_ne_zero (hP_ne0 j)
      have hrk := (hP_orth j).trace_re_eq_rank
      rw [h0, Complex.zero_re] at hrk
      have hz : orthProjRank (P j) (hP_orth j) = 0 := Nat.cast_eq_zero.mp hrk.symm
      omega
    rw [hsum_B, hsum_1]
    field_simp [htr_pc_ne, htr_Pj_ne]
  exact ⟨m_z, hmz_pos, P, fun j => ⟨hP_mem j, hP_comm j⟩,
    fun j => ⟨hP_orth j, hP_ne0 j⟩, hP_disj, hP_sum, htrace_factor⟩

/-! ## 4. Binary Direct-Sum `BlockTree` and Explicit Unitary Block Compression -/

/-- Dimension of `m + 1` repeated direct-sum copies of `ℂ^d`. -/
def repeatDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | m + 1 => d + repeatDim d m

lemma repeatDim_pos {d : ℕ} (hd : 0 < d) : ∀ m : ℕ, 0 < repeatDim d m
  | 0 => hd
  | _ + 1 => Nat.add_pos_left hd _

lemma repeatDim_eq_mul (d : ℕ) : ∀ m : ℕ, repeatDim d m = (m + 1) * d
  | 0 => by simp [repeatDim]
  | m + 1 => by
    simp only [repeatDim, repeatDim_eq_mul d m]
    ring

/-- `(m + 1)`-fold binary direct sum `A ⊕ₘ A ⊕ₘ ... ⊕ₘ A`. -/
def repeatMat {d : ℕ} : (m : ℕ) → Matrix (Fin d) (Fin d) ℂ →
    Matrix (Fin (repeatDim d m)) (Fin (repeatDim d m)) ℂ
  | 0, A => A
  | m + 1, A => A ⊕ₘ repeatMat m A

lemma repeatMat_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ m : ℕ, Matrix.trace (repeatMat m A) = ((m + 1 : ℕ) : ℂ) * Matrix.trace A
  | 0 => by change Matrix.trace A = ((0 + 1 : ℕ) : ℂ) * Matrix.trace A; simp
  | m + 1 => by
    change Matrix.trace (A ⊕ₘ repeatMat m A) = _
    rw [matDirectSum_trace, repeatMat_trace A m]
    push_cast; ring

lemma isHermitian_repeatMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∀ m : ℕ, (repeatMat m A).IsHermitian
  | 0 => hA
  | m + 1 => isHermitian_matDirectSum hA (isHermitian_repeatMat hA m)

lemma isPSD_repeatMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    ∀ m : ℕ, IsPSD (repeatMat m A)
  | 0 => hA
  | m + 1 => isPSD_matDirectSum hA (isPSD_repeatMat hA m)

lemma isPD_repeatMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    ∀ m : ℕ, IsPD (repeatMat m A)
  | 0 => hA
  | m + 1 => isPD_matDirectSum hA (isPD_repeatMat hA m)

lemma matPosRpow_repeatMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (s : ℝ) :
    ∀ m : ℕ, matPosRpow (repeatMat m A) s = repeatMat m (matPosRpow A s)
  | 0 => rfl
  | m + 1 => by
    change matPosRpow (A ⊕ₘ repeatMat m A) s = matPosRpow A s ⊕ₘ repeatMat m (matPosRpow A s)
    rw [matPosRpow_matDirectSum hA (isHermitian_repeatMat hA m) s, matPosRpow_repeatMat hA s m]

/-- Binary direct-sum tree of positive-dimensional Wedderburn blocks `(d_ℓ, m_ℓ + 1)`
    with block dimension `d_ℓ > 0` and multiplicity `k_ℓ = m_ℓ + 1 ≥ 1`. -/
inductive BlockTree : Type
  | leaf (d m_mult : ℕ) (hd : 0 < d) : BlockTree
  | node (L R : BlockTree) : BlockTree

/-- Compressed dimension `∑ ℓ, d_ℓ`. -/
def BlockTree.compDim : BlockTree → ℕ
  | .leaf d _ _ => d
  | .node L R => L.compDim + R.compDim

/-- Unfolded full dimension `∑ ℓ, (m_mult_ℓ + 1) * d_ℓ`. -/
def BlockTree.fullDim : BlockTree → ℕ
  | .leaf d m_mult _ => repeatDim d m_mult
  | .node L R => L.fullDim + R.fullDim

lemma BlockTree.compDim_pos : ∀ T : BlockTree, 0 < T.compDim
  | .leaf _ _ hd => hd
  | .node L _ => Nat.add_pos_left L.compDim_pos _

lemma BlockTree.fullDim_pos : ∀ T : BlockTree, 0 < T.fullDim
  | .leaf _ m_mult hd => repeatDim_pos hd m_mult
  | .node L _ => Nat.add_pos_left L.fullDim_pos _

/-- Type of leaf indices of a `BlockTree`. -/
def BlockTree.LeafIdx : BlockTree → Type
  | .leaf _ _ _ => Unit
  | .node L R => L.LeafIdx ⊕ R.LeafIdx

instance BlockTree.fintypeLeafIdx : ∀ T : BlockTree, Fintype T.LeafIdx
  | .leaf _ _ _ => inferInstanceAs (Fintype Unit)
  | .node L R => @instFintypeSum L.LeafIdx R.LeafIdx (fintypeLeafIdx L) (fintypeLeafIdx R)

instance BlockTree.decidableEqLeafIdx : ∀ T : BlockTree, DecidableEq T.LeafIdx
  | .leaf _ _ _ => inferInstanceAs (DecidableEq Unit)
  | .node L R => @instDecidableEqSum L.LeafIdx R.LeafIdx (decidableEqLeafIdx L) (decidableEqLeafIdx R)

/-- Dimension `d_ℓ` of leaf `ℓ`. -/
def BlockTree.leafDim : ∀ (T : BlockTree), T.LeafIdx → ℕ
  | .leaf d _ _, _ => d
  | .node L _, Sum.inl i => L.leafDim i
  | .node _ R, Sum.inr j => R.leafDim j

/-- Positive integer multiplicity `k_ℓ = m_mult_ℓ + 1 ≥ 1` of leaf `ℓ`. -/
def BlockTree.leafMult : ∀ (T : BlockTree), T.LeafIdx → ℕ
  | .leaf _ m_mult _, _ => m_mult + 1
  | .node L _, Sum.inl i => L.leafMult i
  | .node _ R, Sum.inr j => R.leafMult j

lemma BlockTree.leafDim_pos : ∀ (T : BlockTree) (ℓ : T.LeafIdx), 0 < T.leafDim ℓ
  | .leaf _ _ hd, _ => hd
  | .node L _, Sum.inl i => L.leafDim_pos i
  | .node _ R, Sum.inr j => R.leafDim_pos j

lemma BlockTree.leafMult_pos : ∀ (T : BlockTree) (ℓ : T.LeafIdx), 0 < T.leafMult ℓ
  | .leaf _ _ _, _ => Nat.succ_pos _
  | .node L _, Sum.inl i => L.leafMult_pos i
  | .node _ R, Sum.inr j => R.leafMult_pos j

/-- Assemble leaf matrices into the unfolded repeated direct-sum matrix on `Fin T.fullDim`. -/
def BlockTree.evalFull : ∀ (T : BlockTree),
    (∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ) →
    Matrix (Fin T.fullDim) (Fin T.fullDim) ℂ
  | .leaf _ m_mult _, f => repeatMat m_mult (f ())
  | .node L R, f => L.evalFull (fun i => f (Sum.inl i)) ⊕ₘ R.evalFull (fun j => f (Sum.inr j))

/-- Assemble multiplicity-weighted leaf matrices `k_ℓ • M_ℓ` on `Fin T.compDim`. -/
def BlockTree.evalCompWeighted : ∀ (T : BlockTree),
    (∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ) →
    Matrix (Fin T.compDim) (Fin T.compDim) ℂ
  | .leaf _ m_mult _, f => ((m_mult + 1 : ℕ) : ℂ) • (f ())
  | .node L R, f =>
    L.evalCompWeighted (fun i => f (Sum.inl i)) ⊕ₘ
    R.evalCompWeighted (fun j => f (Sum.inr j))

lemma BlockTree.isHermitian_evalFull : ∀ (T : BlockTree)
    (f : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
    (∀ ℓ, (f ℓ).IsHermitian) → (T.evalFull f).IsHermitian
  | .leaf _ m_mult _, _, hf => isHermitian_repeatMat (hf ()) m_mult
  | .node L R, _, hf =>
    isHermitian_matDirectSum
      (L.isHermitian_evalFull _ fun i => hf (Sum.inl i))
      (R.isHermitian_evalFull _ fun j => hf (Sum.inr j))

lemma BlockTree.isPSD_evalCompWeighted : ∀ (T : BlockTree)
    (f : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
    (∀ ℓ, IsPSD (f ℓ)) → IsPSD (T.evalCompWeighted f)
  | .leaf _ m_mult _, f, hf => by
    change IsPSD ((((m_mult + 1 : ℕ) : ℝ) : ℂ) • f ())
    exact (hf ()).smul_real (by positivity)
  | .node L R, _, hf =>
    isPSD_matDirectSum
      (L.isPSD_evalCompWeighted _ fun i => hf (Sum.inl i))
      (R.isPSD_evalCompWeighted _ fun j => hf (Sum.inr j))

lemma BlockTree.isPD_evalCompWeighted : ∀ (T : BlockTree)
    (f : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
    (∀ ℓ, IsPD (f ℓ)) → IsPD (T.evalCompWeighted f)
  | .leaf d₀ m_mult _, f, hf => by
    let c : ℝ := (m_mult + 1 : ℕ)
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hcp : 0 < c := by dsimp [c]; positivity
    let F₀ : Matrix (Fin d₀) (Fin d₀) ℂ := f ()
    have hF₀ : IsPD F₀ := hf ()
    refine ⟨(hF₀.isPSD.smul_real hc0).1, ?_⟩
    intro (v : Fin d₀ → ℂ) hv
    change 0 < (vecQuad ((c : ℂ) • F₀) v).re
    rw [vecQuad_smul_real]
    exact mul_pos hcp (hF₀.2 v hv)
  | .node L R, _, hf =>
    isPD_matDirectSum
      (L.isPD_evalCompWeighted _ fun i => hf (Sum.inl i))
      (R.isPD_evalCompWeighted _ fun j => hf (Sum.inr j))

/-- Petz trace invariance across `BlockTree`:
    `Tr((evalCompWeighted f)^s * (evalCompWeighted g)^{1-s}) =
     Tr((evalFull f)^s * (evalFull g)^{1-s})` whenever `s + q = 1`! -/
theorem BlockTree.trace_rpow_mul_evalCompWeighted_eq_evalFull :
    ∀ (T : BlockTree)
      (f g : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
      (∀ ℓ, (f ℓ).IsHermitian) → (∀ ℓ, (g ℓ).IsHermitian) →
      ∀ {s q : ℝ}, s + q = 1 →
        Matrix.trace (matPosRpow (T.evalCompWeighted f) s *
          matPosRpow (T.evalCompWeighted g) q) =
        Matrix.trace (matPosRpow (T.evalFull f) s *
          matPosRpow (T.evalFull g) q)
  | .leaf d₀ m_mult _, f, g, hf, hg, s, q, hsq => by
    let k : ℝ := (m_mult + 1 : ℕ)
    have hk : 0 < k := by dsimp [k]; positivity
    let F₀ : Matrix (Fin d₀) (Fin d₀) ℂ := f ()
    let G₀ : Matrix (Fin d₀) (Fin d₀) ℂ := g ()
    have hF₀ : F₀.IsHermitian := hf ()
    have hG₀ : G₀.IsHermitian := hg ()
    change Matrix.trace (matPosRpow ((k : ℂ) • F₀) s * matPosRpow ((k : ℂ) • G₀) q) =
      Matrix.trace (matPosRpow (repeatMat m_mult F₀) s *
        matPosRpow (repeatMat m_mult G₀) q)
    rw [matPosRpow_smul_pos hF₀ hk s, matPosRpow_smul_pos hG₀ hk q,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, ← Real.rpow_add hk s q, hsq, Real.rpow_one]
    have hrep_mul : ∀ (m : ℕ) (X Y : Matrix (Fin d₀) (Fin d₀) ℂ),
        repeatMat m X * repeatMat m Y = repeatMat m (X * Y) := by
      intro m X Y
      induction m with
      | zero => rfl
      | succ m ih =>
        change (X ⊕ₘ repeatMat m X) * (Y ⊕ₘ repeatMat m Y) = (X * Y) ⊕ₘ repeatMat m (X * Y)
        rw [matDirectSum_mul, ih]
    rw [matPosRpow_repeatMat hF₀ s m_mult, matPosRpow_repeatMat hG₀ q m_mult,
        hrep_mul, repeatMat_trace]
    dsimp [k]
  | .node L R, f, g, hf, hg, s, q, hsq => by
    have hLf : (L.evalCompWeighted (fun i => f (Sum.inl i))).IsHermitian := by
      exact (L.isPSD_evalCompWeighted _ fun _ => isPSD_zero _).1 |> fun _ => by
        clear hsq
        -- Direct Hermiticity of `evalCompWeighted`
        have haux : ∀ (T' : BlockTree)
            (u : ∀ ℓ : T'.LeafIdx, Matrix (Fin (T'.leafDim ℓ)) (Fin (T'.leafDim ℓ)) ℂ),
            (∀ ℓ, (u ℓ).IsHermitian) → (T'.evalCompWeighted u).IsHermitian := by
          intro T' u hu
          induction T' with
          | leaf _ m_mult _ =>
            change ((((m_mult + 1 : ℕ) : ℝ) : ℂ) • u ()).IsHermitian
            simp only [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
              (hu ()).eq]
          | node L' R' ihL ihR =>
            exact isHermitian_matDirectSum (ihL _ fun i => hu (Sum.inl i))
              (ihR _ fun j => hu (Sum.inr j))
        exact haux L _ fun i => hf (Sum.inl i)
    have hauxH : ∀ (T' : BlockTree)
        (u : ∀ ℓ : T'.LeafIdx, Matrix (Fin (T'.leafDim ℓ)) (Fin (T'.leafDim ℓ)) ℂ),
        (∀ ℓ, (u ℓ).IsHermitian) → (T'.evalCompWeighted u).IsHermitian := by
      intro T' u hu
      induction T' with
      | leaf _ m_mult _ =>
        change ((((m_mult + 1 : ℕ) : ℝ) : ℂ) • u ()).IsHermitian
        simp only [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          (hu ()).eq]
      | node L' R' ihL ihR =>
        exact isHermitian_matDirectSum (ihL _ fun i => hu (Sum.inl i))
          (ihR _ fun j => hu (Sum.inr j))
    change Matrix.trace (matPosRpow (L.evalCompWeighted _ ⊕ₘ R.evalCompWeighted _) s *
        matPosRpow (L.evalCompWeighted _ ⊕ₘ R.evalCompWeighted _) q) =
      Matrix.trace (matPosRpow (L.evalFull _ ⊕ₘ R.evalFull _) s *
        matPosRpow (L.evalFull _ ⊕ₘ R.evalFull _) q)
    rw [matPosRpow_matDirectSum (hauxH L _ fun i => hf (Sum.inl i))
          (hauxH R _ fun j => hf (Sum.inr j)) s,
        matPosRpow_matDirectSum (hauxH L _ fun i => hg (Sum.inl i))
          (hauxH R _ fun j => hg (Sum.inr j)) q,
        matPosRpow_matDirectSum (L.isHermitian_evalFull _ fun i => hf (Sum.inl i))
          (R.isHermitian_evalFull _ fun j => hf (Sum.inr j)) s,
        matPosRpow_matDirectSum (L.isHermitian_evalFull _ fun i => hg (Sum.inl i))
          (R.isHermitian_evalFull _ fun j => hg (Sum.inr j)) q,
        matDirectSum_mul, matDirectSum_mul, matDirectSum_trace, matDirectSum_trace,
        L.trace_rpow_mul_evalCompWeighted_eq_evalFull _ _ (fun i => hf (Sum.inl i))
          (fun i => hg (Sum.inl i)) hsq,
        R.trace_rpow_mul_evalCompWeighted_eq_evalFull _ _ (fun j => hf (Sum.inr j))
          (fun j => hg (Sum.inr j)) hsq]

/-- Package of an explicit unitary block-tree decomposition and lossless `CPTPMap` compression
    & recovery for a unital `*-`subalgebra `𝒜 ⊆ M_N(ℂ)`. -/
structure UnitaryBlockCompression {N : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)) where
  tree : BlockTree
  hfullDim : tree.fullDim = N
  /-- Global unitary `W : Fin N × Fin tree.fullDim` (`Wᴴ * W = 1` and `W * Wᴴ = 1`). -/
  W : Matrix (Fin N) (Fin tree.fullDim) ℂ
  hWhW : Wᴴ * W = 1
  hWWh : W * Wᴴ = 1
  /-- Isometric block slice `V_ℓ : Matrix (Fin N) (Fin (tree.leafDim ℓ)) ℂ` (`V_ℓᴴ * V_ℓ = 1`),
      inducing the block map `φ_ℓ(X) = V_ℓᴴ * X * V_ℓ`. -/
  V_leaf : ∀ ℓ : tree.LeafIdx, Matrix (Fin N) (Fin (tree.leafDim ℓ)) ℂ
  hV_iso : ∀ ℓ : tree.LeafIdx, (V_leaf ℓ)ᴴ * (V_leaf ℓ) = 1
  /-- Lossless compression & recovery CPTP channels between `N` and `tree.compDim`. -/
  compress : CPTPMap N tree.compDim
  recover : CPTPMap tree.compDim N
  /-- For every `X ∈ 𝒜`, `Wᴴ * X * W` is the exact repeated direct-sum tree of `V_ℓᴴ * X * V_ℓ`! -/
  unitary_block_eq : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
    Wᴴ * X * W = tree.evalFull (fun ℓ => (V_leaf ℓ)ᴴ * X * (V_leaf ℓ))
  /-- For every `X ∈ 𝒜`, `compress.apply X` is the exact multiplicity-weighted direct-sum tree! -/
  compress_block_eq : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
    compress.apply X = tree.evalCompWeighted (fun ℓ => (V_leaf ℓ)ᴴ * X * (V_leaf ℓ))
  /-- Lossless round-trip on `𝒜`: `recover (compress X) = X`. -/
  round_trip : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
    recover.apply (compress.apply X) = X

/-- Rectangular block concatenation `[W₁ | W₂] : Fin N × Fin (d₁ + d₂)` via `finSumFinEquiv`. -/
def hcatMat {N d₁ d₂ : ℕ} (W₁ : Matrix (Fin N) (Fin d₁) ℂ)
    (W₂ : Matrix (Fin N) (Fin d₂) ℂ) : Matrix (Fin N) (Fin (d₁ + d₂)) ℂ :=
  Matrix.of fun i p =>
    match finSumFinEquiv.symm p with
    | Sum.inl j₁ => W₁ i j₁
    | Sum.inr j₂ => W₂ i j₂

lemma hcatMat_conj_mul_hcatMat {N d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin N) (Fin d₁) ℂ) (W₂ : Matrix (Fin N) (Fin d₂) ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ)
    (h12 : W₁ᴴ * X * W₂ = 0) (h21 : W₂ᴴ * X * W₁ = 0) :
    (hcatMat W₁ W₂)ᴴ * X * (hcatMat W₁ W₂) =
      (W₁ᴴ * X * W₁) ⊕ₘ (W₂ᴴ * X * W₂) := by
  ext p q
  rw [← finSumFinEquiv.apply_symm_apply p, ← finSumFinEquiv.apply_symm_apply q]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂
  · rw [matDirectSum_apply_inl_inl]
    simp only [Matrix.mul_apply, conjTranspose_apply, hcatMat, Matrix.of_apply,
      Equiv.symm_apply_apply]
  · rw [matDirectSum_apply_inl_inr]
    have h0 := congrFun (congrFun h12 i₁) j₂
    simpa only [Matrix.mul_apply, conjTranspose_apply, hcatMat, Matrix.of_apply,
      Equiv.symm_apply_apply, Matrix.zero_apply] using h0
  · rw [matDirectSum_apply_inr_inl]
    have h0 := congrFun (congrFun h21 i₂) j₁
    simpa only [Matrix.mul_apply, conjTranspose_apply, hcatMat, Matrix.of_apply,
      Equiv.symm_apply_apply, Matrix.zero_apply] using h0
  · rw [matDirectSum_apply_inr_inr]
    simp only [Matrix.mul_apply, conjTranspose_apply, hcatMat, Matrix.of_apply,
      Equiv.symm_apply_apply]

lemma hcatMat_mul_conj {N d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin N) (Fin d₁) ℂ) (W₂ : Matrix (Fin N) (Fin d₂) ℂ) :
    (hcatMat W₁ W₂) * (hcatMat W₁ W₂)ᴴ = W₁ * W₁ᴴ + W₂ * W₂ᴴ := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Matrix.add_apply]
  congr 1
  · simp [Matrix.mul_apply, conjTranspose_apply, hcatMat]
  · simp [Matrix.mul_apply, conjTranspose_apply, hcatMat]

/-- Unweighted direct-sum assembly `⊕_ℓ M_ℓ` on `Fin T.compDim`. -/
def BlockTree.evalCompUnweighted : ∀ (T : BlockTree),
    (∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ) →
    Matrix (Fin T.compDim) (Fin T.compDim) ℂ
  | .leaf _ _ _, f => f ()
  | .node L R, f =>
    L.evalCompUnweighted (fun i => f (Sum.inl i)) ⊕ₘ
    R.evalCompUnweighted (fun j => f (Sum.inr j))

/-- Embedding isometry `ι_ℓ : Fin T.compDim × Fin (T.leafDim ℓ)` of leaf `ℓ` into `Fin T.compDim`. -/
def BlockTree.compEmbed : ∀ (T : BlockTree) (ℓ : T.LeafIdx),
    Matrix (Fin T.compDim) (Fin (T.leafDim ℓ)) ℂ
  | .leaf d _ _ => fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)
  | .node L R => fun ℓ =>
    match ℓ with
    | Sum.inl i =>
      Matrix.of fun (p : Fin (L.compDim + R.compDim)) a =>
        match finSumFinEquiv.symm p with
        | Sum.inl p₁ => L.compEmbed i p₁ a
        | Sum.inr _ => 0
    | Sum.inr j =>
      Matrix.of fun (p : Fin (L.compDim + R.compDim)) a =>
        match finSumFinEquiv.symm p with
        | Sum.inl _ => 0
        | Sum.inr p₂ => R.compEmbed j p₂ a

lemma BlockTree.compEmbed_node_inl_inl (L R : BlockTree) (i : L.LeafIdx)
    (p₁ : Fin L.compDim) (a : Fin (L.leafDim i)) :
    (BlockTree.node L R).compEmbed (Sum.inl i) (finSumFinEquiv (Sum.inl p₁)) a =
      L.compEmbed i p₁ a := by
  change (match (finSumFinEquiv (m := L.compDim) (n := R.compDim)).symm
      (finSumFinEquiv (Sum.inl p₁)) with
    | Sum.inl q₁ => L.compEmbed i q₁ a
    | Sum.inr _ => 0) = L.compEmbed i p₁ a
  rw [Equiv.symm_apply_apply]

lemma BlockTree.compEmbed_node_inl_inr (L R : BlockTree) (i : L.LeafIdx)
    (p₂ : Fin R.compDim) (a : Fin (L.leafDim i)) :
    (BlockTree.node L R).compEmbed (Sum.inl i) (finSumFinEquiv (Sum.inr p₂)) a = 0 := by
  change (match (finSumFinEquiv (m := L.compDim) (n := R.compDim)).symm
      (finSumFinEquiv (Sum.inr p₂)) with
    | Sum.inl q₁ => L.compEmbed i q₁ a
    | Sum.inr _ => 0) = 0
  rw [Equiv.symm_apply_apply]

lemma BlockTree.compEmbed_node_inr_inl (L R : BlockTree) (j : R.LeafIdx)
    (p₁ : Fin L.compDim) (a : Fin (R.leafDim j)) :
    (BlockTree.node L R).compEmbed (Sum.inr j) (finSumFinEquiv (Sum.inl p₁)) a = 0 := by
  change (match (finSumFinEquiv (m := L.compDim) (n := R.compDim)).symm
      (finSumFinEquiv (Sum.inl p₁)) with
    | Sum.inl _ => 0
    | Sum.inr q₂ => R.compEmbed j q₂ a) = 0
  rw [Equiv.symm_apply_apply]

lemma BlockTree.compEmbed_node_inr_inr (L R : BlockTree) (j : R.LeafIdx)
    (p₂ : Fin R.compDim) (a : Fin (R.leafDim j)) :
    (BlockTree.node L R).compEmbed (Sum.inr j) (finSumFinEquiv (Sum.inr p₂)) a =
      R.compEmbed j p₂ a := by
  change (match (finSumFinEquiv (m := L.compDim) (n := R.compDim)).symm
      (finSumFinEquiv (Sum.inr p₂)) with
    | Sum.inl _ => 0
    | Sum.inr q₂ => R.compEmbed j q₂ a) = R.compEmbed j p₂ a
  rw [Equiv.symm_apply_apply]

lemma BlockTree.compEmbed_conj_mul_self : ∀ (T : BlockTree) (ℓ : T.LeafIdx),
    (T.compEmbed ℓ)ᴴ * (T.compEmbed ℓ) = 1
  | .leaf d _ _, () => by
    change (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * (1 : Matrix (Fin d) (Fin d) ℂ) = 1
    simp
  | .node L R, Sum.inl i => by
    refine Eq.trans ?_ (L.compEmbed_conj_mul_self i)
    ext a b
    change (∑ p : Fin (L.compDim + R.compDim),
        star ((BlockTree.node L R).compEmbed (Sum.inl i) p a) *
          (BlockTree.node L R).compEmbed (Sum.inl i) p b) =
      ∑ p₁ : Fin L.compDim, star (L.compEmbed i p₁ a) * L.compEmbed i p₁ b
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ p₁ : Fin L.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inl i) (finSumFinEquiv (Sum.inl p₁)) a) *
          (BlockTree.node L R).compEmbed (Sum.inl i) (finSumFinEquiv (Sum.inl p₁)) b) =
        ∑ p₁ : Fin L.compDim, star (L.compEmbed i p₁ a) * L.compEmbed i p₁ b :=
      Finset.sum_congr rfl fun p₁ _ =>
        congrArg₂ (· * ·)
          (congrArg star (BlockTree.compEmbed_node_inl_inl L R i p₁ a))
          (BlockTree.compEmbed_node_inl_inl L R i p₁ b)
    have h2 : (∑ p₂ : Fin R.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inl i) (finSumFinEquiv (Sum.inr p₂)) a) *
          (BlockTree.node L R).compEmbed (Sum.inl i) (finSumFinEquiv (Sum.inr p₂)) b) = 0 :=
      Finset.sum_eq_zero fun p₂ _ =>
        mul_eq_zero_of_left
          ((congrArg star (BlockTree.compEmbed_node_inl_inr L R i p₂ a)).trans (star_zero ℂ)) _
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
  | .node L R, Sum.inr j => by
    refine Eq.trans ?_ (R.compEmbed_conj_mul_self j)
    ext a b
    change (∑ p : Fin (L.compDim + R.compDim),
        star ((BlockTree.node L R).compEmbed (Sum.inr j) p a) *
          (BlockTree.node L R).compEmbed (Sum.inr j) p b) =
      ∑ p₂ : Fin R.compDim, star (R.compEmbed j p₂ a) * R.compEmbed j p₂ b
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ p₁ : Fin L.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inr j) (finSumFinEquiv (Sum.inl p₁)) a) *
          (BlockTree.node L R).compEmbed (Sum.inr j) (finSumFinEquiv (Sum.inl p₁)) b) = 0 :=
      Finset.sum_eq_zero fun p₁ _ =>
        mul_eq_zero_of_left
          ((congrArg star (BlockTree.compEmbed_node_inr_inl L R j p₁ a)).trans (star_zero ℂ)) _
    have h2 : (∑ p₂ : Fin R.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inr j) (finSumFinEquiv (Sum.inr p₂)) a) *
          (BlockTree.node L R).compEmbed (Sum.inr j) (finSumFinEquiv (Sum.inr p₂)) b) =
        ∑ p₂ : Fin R.compDim, star (R.compEmbed j p₂ a) * R.compEmbed j p₂ b :=
      Finset.sum_congr rfl fun p₂ _ =>
        congrArg₂ (· * ·)
          (congrArg star (BlockTree.compEmbed_node_inr_inr L R j p₂ a))
          (BlockTree.compEmbed_node_inr_inr L R j p₂ b)
    exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)

lemma BlockTree.compEmbed_conj_mul_of_ne : ∀ (T : BlockTree) {ℓ₁ ℓ₂ : T.LeafIdx},
    ℓ₁ ≠ ℓ₂ → (T.compEmbed ℓ₁)ᴴ * (T.compEmbed ℓ₂) = 0
  | .leaf _ _ _, (), (), hne => False.elim (hne rfl)
  | .node L R, Sum.inl i₁, Sum.inl i₂, hne => by
    have hi_ne : i₁ ≠ i₂ := fun h => hne (congrArg Sum.inl h)
    refine Eq.trans ?_ (L.compEmbed_conj_mul_of_ne hi_ne)
    ext a b
    change (∑ p : Fin (L.compDim + R.compDim),
        star ((BlockTree.node L R).compEmbed (Sum.inl i₁) p a) *
          (BlockTree.node L R).compEmbed (Sum.inl i₂) p b) =
      ∑ p₁ : Fin L.compDim, star (L.compEmbed i₁ p₁ a) * L.compEmbed i₂ p₁ b
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ p₁ : Fin L.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inl i₁) (finSumFinEquiv (Sum.inl p₁)) a) *
          (BlockTree.node L R).compEmbed (Sum.inl i₂) (finSumFinEquiv (Sum.inl p₁)) b) =
        ∑ p₁ : Fin L.compDim, star (L.compEmbed i₁ p₁ a) * L.compEmbed i₂ p₁ b :=
      Finset.sum_congr rfl fun p₁ _ =>
        congrArg₂ (· * ·)
          (congrArg star (BlockTree.compEmbed_node_inl_inl L R i₁ p₁ a))
          (BlockTree.compEmbed_node_inl_inl L R i₂ p₁ b)
    have h2 : (∑ p₂ : Fin R.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inl i₁) (finSumFinEquiv (Sum.inr p₂)) a) *
          (BlockTree.node L R).compEmbed (Sum.inl i₂) (finSumFinEquiv (Sum.inr p₂)) b) = 0 :=
      Finset.sum_eq_zero fun p₂ _ =>
        mul_eq_zero_of_left
          ((congrArg star (BlockTree.compEmbed_node_inl_inr L R i₁ p₂ a)).trans (star_zero ℂ)) _
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
  | .node L R, Sum.inl i₁, Sum.inr j₂, _ => by
    ext a b
    change (∑ p : Fin (L.compDim + R.compDim),
        star ((BlockTree.node L R).compEmbed (Sum.inl i₁) p a) *
          (BlockTree.node L R).compEmbed (Sum.inr j₂) p b) = 0
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ p₁ : Fin L.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inl i₁) (finSumFinEquiv (Sum.inl p₁)) a) *
          (BlockTree.node L R).compEmbed (Sum.inr j₂) (finSumFinEquiv (Sum.inl p₁)) b) = 0 :=
      Finset.sum_eq_zero fun p₁ _ =>
        mul_eq_zero_of_right _ (BlockTree.compEmbed_node_inr_inl L R j₂ p₁ b)
    have h2 : (∑ p₂ : Fin R.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inl i₁) (finSumFinEquiv (Sum.inr p₂)) a) *
          (BlockTree.node L R).compEmbed (Sum.inr j₂) (finSumFinEquiv (Sum.inr p₂)) b) = 0 :=
      Finset.sum_eq_zero fun p₂ _ =>
        mul_eq_zero_of_left
          ((congrArg star (BlockTree.compEmbed_node_inl_inr L R i₁ p₂ a)).trans (star_zero ℂ)) _
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
  | .node L R, Sum.inr j₁, Sum.inl i₂, _ => by
    ext a b
    change (∑ p : Fin (L.compDim + R.compDim),
        star ((BlockTree.node L R).compEmbed (Sum.inr j₁) p a) *
          (BlockTree.node L R).compEmbed (Sum.inl i₂) p b) = 0
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ p₁ : Fin L.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inr j₁) (finSumFinEquiv (Sum.inl p₁)) a) *
          (BlockTree.node L R).compEmbed (Sum.inl i₂) (finSumFinEquiv (Sum.inl p₁)) b) = 0 :=
      Finset.sum_eq_zero fun p₁ _ =>
        mul_eq_zero_of_left
          ((congrArg star (BlockTree.compEmbed_node_inr_inl L R j₁ p₁ a)).trans (star_zero ℂ)) _
    have h2 : (∑ p₂ : Fin R.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inr j₁) (finSumFinEquiv (Sum.inr p₂)) a) *
          (BlockTree.node L R).compEmbed (Sum.inl i₂) (finSumFinEquiv (Sum.inr p₂)) b) = 0 :=
      Finset.sum_eq_zero fun p₂ _ =>
        mul_eq_zero_of_right _ (BlockTree.compEmbed_node_inl_inr L R i₂ p₂ b)
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
  | .node L R, Sum.inr j₁, Sum.inr j₂, hne => by
    have hj_ne : j₁ ≠ j₂ := fun h => hne (congrArg Sum.inr h)
    refine Eq.trans ?_ (R.compEmbed_conj_mul_of_ne hj_ne)
    ext a b
    change (∑ p : Fin (L.compDim + R.compDim),
        star ((BlockTree.node L R).compEmbed (Sum.inr j₁) p a) *
          (BlockTree.node L R).compEmbed (Sum.inr j₂) p b) =
      ∑ p₂ : Fin R.compDim, star (R.compEmbed j₁ p₂ a) * R.compEmbed j₂ p₂ b
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ p₁ : Fin L.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inr j₁) (finSumFinEquiv (Sum.inl p₁)) a) *
          (BlockTree.node L R).compEmbed (Sum.inr j₂) (finSumFinEquiv (Sum.inl p₁)) b) = 0 :=
      Finset.sum_eq_zero fun p₁ _ =>
        mul_eq_zero_of_left
          ((congrArg star (BlockTree.compEmbed_node_inr_inl L R j₁ p₁ a)).trans (star_zero ℂ)) _
    have h2 : (∑ p₂ : Fin R.compDim,
        star ((BlockTree.node L R).compEmbed (Sum.inr j₁) (finSumFinEquiv (Sum.inr p₂)) a) *
          (BlockTree.node L R).compEmbed (Sum.inr j₂) (finSumFinEquiv (Sum.inr p₂)) b) =
        ∑ p₂ : Fin R.compDim, star (R.compEmbed j₁ p₂ a) * R.compEmbed j₂ p₂ b :=
      Finset.sum_congr rfl fun p₂ _ =>
        congrArg₂ (· * ·)
          (congrArg star (BlockTree.compEmbed_node_inr_inr L R j₁ p₂ a))
          (BlockTree.compEmbed_node_inr_inr L R j₂ p₂ b)
    exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)

lemma BlockTree.sum_compEmbed_conj : ∀ (T : BlockTree)
    (f : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
    (∑ ℓ : T.LeafIdx, (T.compEmbed ℓ) * (f ℓ) * (T.compEmbed ℓ)ᴴ) =
      T.evalCompUnweighted f
  | .leaf d _ _, f => by
    let F₀ : Matrix (Fin d) (Fin d) ℂ := f ()
    change (∑ _ : Unit, (1 : Matrix (Fin d) (Fin d) ℂ) * F₀ * (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ) = F₀
    simp
  | .node L R, f => by
    change (∑ ℓ : L.LeafIdx ⊕ R.LeafIdx,
        (BlockTree.node L R).compEmbed ℓ * f ℓ * ((BlockTree.node L R).compEmbed ℓ)ᴴ) =
      L.evalCompUnweighted (fun i => f (Sum.inl i)) ⊕ₘ
      R.evalCompUnweighted (fun j => f (Sum.inr j))
    rw [Fintype.sum_sum_type,
        ← L.sum_compEmbed_conj (fun i => f (Sum.inl i)),
        ← R.sum_compEmbed_conj (fun j => f (Sum.inr j))]
    ext p q
    simp only [Matrix.add_apply, Matrix.sum_apply]
    rw [← finSumFinEquiv.apply_symm_apply p, ← finSumFinEquiv.apply_symm_apply q]
    rcases finSumFinEquiv.symm p with p₁ | p₂ <;>
      rcases finSumFinEquiv.symm q with q₁ | q₂
    · rw [matDirectSum_apply_inl_inl, Matrix.sum_apply]
      have hR0 : (∑ x : R.LeafIdx,
          ((BlockTree.node L R).compEmbed (Sum.inr x) * f (Sum.inr x) *
            ((BlockTree.node L R).compEmbed (Sum.inr x))ᴴ)
            (finSumFinEquiv (Sum.inl p₁)) (finSumFinEquiv (Sum.inl q₁))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (∑ b : Fin (R.leafDim x),
            (∑ a : Fin (R.leafDim x),
              (BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inl p₁)) a *
                f (Sum.inr x) a b) *
              star ((BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inl q₁)) b)) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Finset.sum_eq_zero fun a _ => by rw [BlockTree.compEmbed_node_inr_inl, zero_mul],
            zero_mul]
      rw [hR0, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (∑ b : Fin (L.leafDim x),
          (∑ a : Fin (L.leafDim x),
            (BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inl p₁)) a *
              f (Sum.inl x) a b) *
            star ((BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inl q₁)) b)) =
        (∑ b : Fin (L.leafDim x),
          (∑ a : Fin (L.leafDim x), L.compEmbed x p₁ a * f (Sum.inl x) a b) *
            star (L.compEmbed x q₁ b))
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [BlockTree.compEmbed_node_inl_inl]
      refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
      rw [BlockTree.compEmbed_node_inl_inl]
    · rw [matDirectSum_apply_inl_inr]
      have hL0 : (∑ x : L.LeafIdx,
          ((BlockTree.node L R).compEmbed (Sum.inl x) * f (Sum.inl x) *
            ((BlockTree.node L R).compEmbed (Sum.inl x))ᴴ)
            (finSumFinEquiv (Sum.inl p₁)) (finSumFinEquiv (Sum.inr q₂))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (∑ b : Fin (L.leafDim x),
            (∑ a : Fin (L.leafDim x),
              (BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inl p₁)) a *
                f (Sum.inl x) a b) *
              star ((BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inr q₂)) b)) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [BlockTree.compEmbed_node_inl_inr, star_zero, mul_zero]
      have hR0 : (∑ x : R.LeafIdx,
          ((BlockTree.node L R).compEmbed (Sum.inr x) * f (Sum.inr x) *
            ((BlockTree.node L R).compEmbed (Sum.inr x))ᴴ)
            (finSumFinEquiv (Sum.inl p₁)) (finSumFinEquiv (Sum.inr q₂))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (∑ b : Fin (R.leafDim x),
            (∑ a : Fin (R.leafDim x),
              (BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inl p₁)) a *
                f (Sum.inr x) a b) *
              star ((BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inr q₂)) b)) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Finset.sum_eq_zero fun a _ => by rw [BlockTree.compEmbed_node_inr_inl, zero_mul],
            zero_mul]
      rw [hL0, hR0, add_zero]
    · rw [matDirectSum_apply_inr_inl]
      have hL0 : (∑ x : L.LeafIdx,
          ((BlockTree.node L R).compEmbed (Sum.inl x) * f (Sum.inl x) *
            ((BlockTree.node L R).compEmbed (Sum.inl x))ᴴ)
            (finSumFinEquiv (Sum.inr p₂)) (finSumFinEquiv (Sum.inl q₁))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (∑ b : Fin (L.leafDim x),
            (∑ a : Fin (L.leafDim x),
              (BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inr p₂)) a *
                f (Sum.inl x) a b) *
              star ((BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inl q₁)) b)) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Finset.sum_eq_zero fun a _ => by rw [BlockTree.compEmbed_node_inl_inr, zero_mul],
            zero_mul]
      have hR0 : (∑ x : R.LeafIdx,
          ((BlockTree.node L R).compEmbed (Sum.inr x) * f (Sum.inr x) *
            ((BlockTree.node L R).compEmbed (Sum.inr x))ᴴ)
            (finSumFinEquiv (Sum.inr p₂)) (finSumFinEquiv (Sum.inl q₁))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (∑ b : Fin (R.leafDim x),
            (∑ a : Fin (R.leafDim x),
              (BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inr p₂)) a *
                f (Sum.inr x) a b) *
              star ((BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inl q₁)) b)) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [BlockTree.compEmbed_node_inr_inl, star_zero, mul_zero]
      rw [hL0, hR0, add_zero]
    · rw [matDirectSum_apply_inr_inr, Matrix.sum_apply]
      have hL0 : (∑ x : L.LeafIdx,
          ((BlockTree.node L R).compEmbed (Sum.inl x) * f (Sum.inl x) *
            ((BlockTree.node L R).compEmbed (Sum.inl x))ᴴ)
            (finSumFinEquiv (Sum.inr p₂)) (finSumFinEquiv (Sum.inr q₂))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (∑ b : Fin (L.leafDim x),
            (∑ a : Fin (L.leafDim x),
              (BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inr p₂)) a *
                f (Sum.inl x) a b) *
              star ((BlockTree.node L R).compEmbed (Sum.inl x) (finSumFinEquiv (Sum.inr q₂)) b)) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Finset.sum_eq_zero fun a _ => by rw [BlockTree.compEmbed_node_inl_inr, zero_mul],
            zero_mul]
      rw [hL0, zero_add]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (∑ b : Fin (R.leafDim x),
          (∑ a : Fin (R.leafDim x),
            (BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inr p₂)) a *
              f (Sum.inr x) a b) *
            star ((BlockTree.node L R).compEmbed (Sum.inr x) (finSumFinEquiv (Sum.inr q₂)) b)) =
        (∑ b : Fin (R.leafDim x),
          (∑ a : Fin (R.leafDim x), R.compEmbed x p₂ a * f (Sum.inr x) a b) *
            star (R.compEmbed x q₂ b))
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [BlockTree.compEmbed_node_inr_inr]
      refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
      rw [BlockTree.compEmbed_node_inr_inr]

lemma BlockTree.sum_compEmbed_weighted_eq_evalCompWeighted : ∀ (T : BlockTree)
    (f : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
    (∑ ℓ : T.LeafIdx,
       (T.compEmbed ℓ) * (((T.leafMult ℓ : ℕ) : ℂ) • f ℓ) * (T.compEmbed ℓ)ᴴ) =
    T.evalCompWeighted f
  | .leaf _ _ _, f => by
    rw [BlockTree.sum_compEmbed_conj (.leaf _ _ _) (fun ℓ => (((BlockTree.leaf _ _ _).leafMult ℓ : ℕ) : ℂ) • f ℓ)]
    rfl
  | .node L R, f => by
    rw [BlockTree.sum_compEmbed_conj (.node L R)]
    have ihL := L.sum_compEmbed_weighted_eq_evalCompWeighted (fun i => f (Sum.inl i))
    have ihR := R.sum_compEmbed_weighted_eq_evalCompWeighted (fun j => f (Sum.inr j))
    rw [L.sum_compEmbed_conj] at ihL
    rw [R.sum_compEmbed_conj] at ihR
    exact congrArg₂ matDirectSum ihL ihR

lemma BlockTree.sum_compEmbed_one (T : BlockTree) :
    (∑ ℓ : T.LeafIdx, (T.compEmbed ℓ) * (T.compEmbed ℓ)ᴴ) = 1 := by
  have h := T.sum_compEmbed_conj (fun ℓ => (1 : Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ))
  simp only [Matrix.mul_one] at h
  rw [h]
  clear h
  induction T with
  | leaf _ _ _ => rfl
  | node L R ihL ihR =>
    change L.evalCompUnweighted (fun _ => 1) ⊕ₘ R.evalCompUnweighted (fun _ => 1) = 1
    rw [ihL, ihR, matDirectSum_one]

/-- Concatenate `m + 1` matrices `Fin N × Fin d` into `Fin N × Fin (repeatDim d m)`. -/
def hcatRepeat {N d : ℕ} : ∀ (m : ℕ),
    (Fin (m + 1) → Matrix (Fin N) (Fin d) ℂ) → Matrix (Fin N) (Fin (repeatDim d m)) ℂ
  | 0, V => V 0
  | m + 1, V => hcatMat (V 0) (hcatRepeat m (fun α => V α.succ))

lemma hcatRepeat_mul_conj {N d : ℕ} : ∀ (m : ℕ)
    (V : Fin (m + 1) → Matrix (Fin N) (Fin d) ℂ),
    (hcatRepeat m V) * (hcatRepeat m V)ᴴ = ∑ α : Fin (m + 1), (V α) * (V α)ᴴ
  | 0, V => by
    rw [Fin.sum_univ_one]; rfl
  | m + 1, V => by
    have hmul : (hcatRepeat (m + 1) V) * (hcatRepeat (m + 1) V)ᴴ =
        (V 0) * (V 0)ᴴ + (hcatRepeat m (fun α => V α.succ)) *
          (hcatRepeat m (fun α => V α.succ))ᴴ :=
      hcatMat_mul_conj (V 0) (hcatRepeat m (fun α => V α.succ))
    rw [hmul, hcatRepeat_mul_conj m, Fin.sum_univ_succ (fun α : Fin (m + 2) => (V α) * (V α)ᴴ)]

lemma hcatRepeat_conj_mul_self {N d : ℕ} : ∀ (m : ℕ)
    (V : Fin (m + 1) → Matrix (Fin N) (Fin d) ℂ),
    (∀ α β : Fin (m + 1), (V α)ᴴ * (V β) = if α = β then 1 else 0) →
    ∀ (X : Matrix (Fin N) (Fin N) ℂ),
    (∀ α β : Fin (m + 1), (V α)ᴴ * X * (V β) =
      if α = β then (V 0)ᴴ * X * (V 0) else 0) →
    (hcatRepeat m V)ᴴ * X * (hcatRepeat m V) = repeatMat m ((V 0)ᴴ * X * (V 0))
  | 0, V, _, X, _ => rfl
  | m + 1, V, horth, X, hX_diag => by
    let Vtl : Fin (m + 1) → Matrix (Fin N) (Fin d) ℂ := fun α => V α.succ
    have h12 : (V 0)ᴴ * X * (hcatRepeat m Vtl) = 0 := by
      -- Prove for general `V₀` orthogonal in `X` to all `Vtl α`
      have haux : ∀ (k : ℕ) (U : Fin (k + 1) → Matrix (Fin N) (Fin d) ℂ),
          (∀ α : Fin (k + 1), (V 0)ᴴ * X * (U α) = 0) →
          (V 0)ᴴ * X * (hcatRepeat k U) = 0 := by
        intro k
        induction k with
        | zero => intro U hU; exact hU 0
        | succ k ih =>
          intro U hU
          ext i p
          change (∑ x : Fin N, ((V 0)ᴴ * X) i x * hcatMat (U 0) (hcatRepeat k _) x p) = 0
          rw [← finSumFinEquiv.apply_symm_apply p]
          rcases finSumFinEquiv.symm p with j₁ | j₂
          · have h0 := congrFun (congrFun (hU 0) i) j₁
            simpa [hcatMat, Matrix.mul_apply] using h0
          · have h0 := congrFun (congrFun (ih (fun α => U α.succ) (fun α => hU α.succ)) i) j₂
            simpa [hcatMat, Matrix.mul_apply] using h0
      exact haux m Vtl fun α => by
        rw [hX_diag 0 α.succ]
        have hne : (0 : Fin (m + 2)) ≠ α.succ := (Fin.succ_ne_zero α).symm
        simp [hne]
    have h21 : (hcatRepeat m Vtl)ᴴ * X * (V 0) = 0 := by
      have haux : ∀ (k : ℕ) (U : Fin (k + 1) → Matrix (Fin N) (Fin d) ℂ),
          (∀ α : Fin (k + 1), (U α)ᴴ * X * (V 0) = 0) →
          (hcatRepeat k U)ᴴ * X * (V 0) = 0 := by
        intro k
        induction k with
        | zero => intro U hU; exact hU 0
        | succ k ih =>
          intro U hU
          ext p j
          change (∑ y : Fin N, (∑ x : Fin N, star (hcatMat (U 0) (hcatRepeat k _) x p) * X x y) *
            V 0 y j) = 0
          rw [← finSumFinEquiv.apply_symm_apply p]
          rcases finSumFinEquiv.symm p with i₁ | i₂
          · have h0 := congrFun (congrFun (hU 0) i₁) j
            simpa [hcatMat, Matrix.mul_apply, conjTranspose_apply] using h0
          · have h0 := congrFun (congrFun (ih (fun α => U α.succ) (fun α => hU α.succ)) i₂) j
            simpa [hcatMat, Matrix.mul_apply, conjTranspose_apply] using h0
      exact haux m Vtl fun α => by
        rw [hX_diag α.succ 0]
        simp [Fin.succ_ne_zero α]
    have hconj_eq : (hcatRepeat (m + 1) V)ᴴ * X * (hcatRepeat (m + 1) V) =
        ((V 0)ᴴ * X * (V 0)) ⊕ₘ ((hcatRepeat m Vtl)ᴴ * X * (hcatRepeat m Vtl)) :=
      hcatMat_conj_mul_hcatMat (V 0) (hcatRepeat m Vtl) X h12 h21
    rw [hconj_eq]
    change ((V 0)ᴴ * X * (V 0)) ⊕ₘ ((hcatRepeat m Vtl)ᴴ * X * (hcatRepeat m Vtl)) =
      ((V 0)ᴴ * X * (V 0)) ⊕ₘ repeatMat m ((V 0)ᴴ * X * (V 0))
    congr 1
    have hVtl_0 : (Vtl 0)ᴴ * X * (Vtl 0) = (V 0)ᴴ * X * (V 0) := by
      change (V (Fin.succ 0))ᴴ * X * (V (Fin.succ 0)) = (V 0)ᴴ * X * (V 0)
      rw [hX_diag (Fin.succ 0) (Fin.succ 0)]
      simp only [↓reduceIte]
    rw [← hVtl_0]
    refine hcatRepeat_conj_mul_self m Vtl
      (fun α β => by
        dsimp [Vtl]; rw [horth α.succ β.succ]
        by_cases h : α = β
        · subst h; simp
        · have hne : α.succ ≠ β.succ := fun hs => h (Fin.succ_injective _ hs)
          simp [h, hne])
      X
      (fun α β => by
        rw [hVtl_0]
        change (V α.succ)ᴴ * X * (V β.succ) = _
        rw [hX_diag α.succ β.succ]
        by_cases h : α = β
        · subst h; simp
        · have hne : α.succ ≠ β.succ := fun hs => h (Fin.succ_injective _ hs)
          simp [h, hne])

/-- Master explicit unitary block-tree & lossless `CPTPMap` compression theorem for ANY unital
    `*-`subalgebra `𝒜 ⊆ M_N(ℂ)` (`N > 0`), with `tree.compDim = sk.m` (number of minimal
    projections in a resolution of `1 ∈ 𝒜`). -/
theorem exists_starSubalg_unitary_block_compression_of_skeleton {N : ℕ}
    {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)} (h𝒜 : IsUnitalStarSubalg 𝒜)
    (sk : StarSubalgSkeleton 𝒜) :
    ∃ C : UnitaryBlockCompression 𝒜, C.tree.compDim = sk.m := by
  classical
  let Reps : Finset (Fin sk.m) := Finset.univ.image sk.rep
  have hReps_ne : Reps.Nonempty :=
    ⟨sk.rep ⟨0, sk.hm_pos⟩, Finset.mem_image_of_mem sk.rep (Finset.mem_univ _)⟩
  let m_z : ℕ := Reps.card
  have hmz_pos : 0 < m_z := Finset.card_pos.mpr hReps_ne
  let e_z : Fin m_z ≃ { c : Fin sk.m // c ∈ Reps } :=
    (Fintype.equivFinOfCardEq (by simp [m_z, Fintype.card_subtype])).symm
  let cOf : Fin m_z → Fin sk.m := fun j => (e_z j).1
  let fiber : Fin m_z → Finset (Fin sk.m) :=
    fun j => Finset.univ.filter (fun r : Fin sk.m => sk.rep r = cOf j)
  have hc_in_fiber : ∀ j : Fin m_z, cOf j ∈ fiber j := by
    intro j
    rcases Finset.mem_image.mp (e_z j).2 with ⟨r₀, _, hr₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [cOf]; rw [← hr₀, sk.rep_idem r₀]
  let d_j : Fin m_z → ℕ := fun j => (fiber j).card
  have hdj_pos : ∀ j : Fin m_z, 0 < d_j j :=
    fun j => Finset.card_pos.mpr ⟨cOf j, hc_in_fiber j⟩
  let e_fib : ∀ j : Fin m_z, Fin (d_j j) ≃ { r : Fin sk.m // r ∈ fiber j } :=
    fun j => (Fintype.equivFinOfCardEq (by simp [d_j, Fintype.card_subtype])).symm
  let rk_j : Fin m_z → ℕ := fun j => orthProjRank (sk.p (cOf j)) (sk.p_min (cOf j)).1.2
  have hrkj_pos : ∀ j : Fin m_z, 0 < rk_j j :=
    fun j => (sk.p_min (cOf j)).1.2.rank_pos_of_ne_zero (sk.p_min (cOf j)).2.1
  let m_mult_j : Fin m_z → ℕ := fun j => rk_j j - 1
  have hm_mult_succ : ∀ j : Fin m_z, m_mult_j j + 1 = rk_j j :=
    fun j => Nat.sub_add_cancel (hrkj_pos j)
  let ecast_j : ∀ j : Fin m_z, Fin (m_mult_j j + 1) ≃ Fin (rk_j j) :=
    fun j => finCongr (hm_mult_succ j)
  -- Range basis isometry `E_j : Fin N × Fin (m_mult_j j + 1)` of `p (cOf j)`
  let E_j : ∀ j : Fin m_z, Matrix (Fin N) (Fin (m_mult_j j + 1)) ℂ := fun j =>
    Matrix.of fun i α =>
      orthProjRangeIsometry (sk.p_min (cOf j)).1.2 i (ecast_j j α)
  have hEj_props : ∀ j : Fin m_z,
      (E_j j)ᴴ * (E_j j) = 1 ∧
      (E_j j) * (E_j j)ᴴ = sk.p (cOf j) ∧
      sk.p (cOf j) * (E_j j) = E_j j := by
    intro j
    rcases orthProjRangeIsometry_props (sk.p_min (cOf j)).1.2 with ⟨h1, h2, h3⟩
    let ecast := ecast_j j
    refine ⟨?_, ?_, ?_⟩
    · ext α β
      have hαβ := congrFun (congrFun h1 (ecast α)) (ecast β)
      simp only [E_j, ecast, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply] at hαβ ⊢
      by_cases h : α = β
      · subst h
        simpa only [Matrix.one_apply_eq] using hαβ
      · have hne : ecast_j j α ≠ ecast_j j β := fun he => h ((ecast_j j).injective he)
        rw [Matrix.one_apply_ne hne] at hαβ
        rw [Matrix.one_apply_ne h]
        exact hαβ
    · rw [← h2]
      ext i₁ i₂
      simp only [E_j, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      exact (ecast_j j).sum_comp (fun γ : Fin (rk_j j) =>
        orthProjRangeIsometry (sk.p_min (cOf j)).1.2 i₁ γ *
          star (orthProjRangeIsometry (sk.p_min (cOf j)).1.2 i₂ γ))
    · ext i α
      have hiα := congrFun (congrFun h3 i) (ecast_j j α)
      simpa [E_j, Matrix.mul_apply] using hiα
  -- Block slice isometries `V_j α : Matrix (Fin N) (Fin (d_j j)) ℂ`
  let V_j : ∀ (j : Fin m_z), Fin (m_mult_j j + 1) → Matrix (Fin N) (Fin (d_j j)) ℂ :=
    fun j α => Matrix.of fun i a =>
      (sk.v ((e_fib j a).1) * E_j j) i α
  -- Key properties of `V_j`!
  have hVj_range : ∀ (j : Fin m_z) (α : Fin (m_mult_j j + 1)) (a : Fin (d_j j)),
      ∀ j' : Fin m_z, j' ≠ j →
        ∀ r' ∈ fiber j', sk.p r' *ᵥ (fun i => V_j j α i a) = 0 := by
    intro j α a j' hne r' hr'
    let r := (e_fib j a).1
    have hrr' : r' ≠ r := by
      intro heq
      have h1 : sk.rep r = cOf j := (Finset.mem_filter.mp (e_fib j a).2).2
      have h2 : sk.rep r' = cOf j' := (Finset.mem_filter.mp hr').2
      rw [heq] at h2
      exact hne (e_z.injective (Subtype.ext (h2.symm.trans h1)))
    have hcol : (fun i => V_j j α i a) = sk.p r *ᵥ (fun i => V_j j α i a) := by
      ext i
      have hmat : sk.p r * (sk.v r * E_j j) = sk.v r * E_j j := by
        rw [← Matrix.mul_assoc, sk.p_v r]
      have hi := congrFun (congrFun hmat i) α
      simpa [V_j, mulVec, dotProduct, Matrix.mul_apply] using hi.symm
    rw [hcol, mulVec_mulVec, sk.p_mul r' r]
    simp only [hrr', ↓reduceIte, zero_mulVec]
  -- Corner matrix identity: for `X ∈ 𝒜`, `(V_j j α)ᴴ * X * (V_j j β) = δ_{α, β} • M_j(X)`!
  let μ_entry : ∀ (j : Fin m_z), Matrix (Fin N) (Fin N) ℂ → Fin (d_j j) → Fin (d_j j) → ℂ :=
    fun j X a b =>
      Matrix.trace ((sk.v (e_fib j a).1)ᴴ * X * sk.v (e_fib j b).1) /
        Matrix.trace (sk.p (cOf j))
  have hvrXvr_eq : ∀ (j : Fin m_z) {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      ∀ a b : Fin (d_j j),
        (sk.v (e_fib j a).1)ᴴ * X * sk.v (e_fib j b).1 =
          (μ_entry j X a b) • sk.p (cOf j) := by
    intro j X hX a b
    let ra := (e_fib j a).1
    let rb := (e_fib j b).1
    have hra : sk.rep ra = cOf j := (Finset.mem_filter.mp (e_fib j a).2).2
    have hrb : sk.rep rb = cOf j := (Finset.mem_filter.mp (e_fib j b).2).2
    have hY_mem : (sk.v ra)ᴴ * X * sk.v rb ∈ 𝒜 :=
      h𝒜.mul_mem (h𝒜.mul_mem (h𝒜.star_mem (sk.v_mem ra)) hX) (sk.v_mem rb)
    have hY_corner : sk.p (cOf j) * ((sk.v ra)ᴴ * X * sk.v rb) * sk.p (cOf j) =
        (sk.v ra)ᴴ * X * sk.v rb := by
      have hL : sk.p (cOf j) * (sk.v ra)ᴴ = (sk.v ra)ᴴ := by
        have h := congrArg Matrix.conjTranspose (sk.v_p ra)
        rw [conjTranspose_mul, (sk.p_min (sk.rep ra)).1.2.1.eq, hra] at h; exact h
      have hR : sk.v rb * sk.p (cOf j) = sk.v rb := by rw [← hrb]; exact sk.v_p rb
      calc
        sk.p (cOf j) * ((sk.v ra)ᴴ * X * sk.v rb) * sk.p (cOf j)
            = (sk.p (cOf j) * (sk.v ra)ᴴ) * X * (sk.v rb * sk.p (cOf j)) := by
              simp [Matrix.mul_assoc]
        _ = (sk.v ra)ᴴ * X * sk.v rb := by rw [hL, hR]
    have hsc := minProj_corner_eq_smul h𝒜 (sk.p_min (cOf j)) hY_mem
    rw [hY_corner] at hsc
    exact hsc
  have hVj_entry_formula : ∀ (j₁ j₂ : Fin m_z) (X : Matrix (Fin N) (Fin N) ℂ)
      (α : Fin (m_mult_j j₁ + 1)) (β : Fin (m_mult_j j₂ + 1))
      (a : Fin (d_j j₁)) (b : Fin (d_j j₂)),
        ((V_j j₁ α)ᴴ * X * (V_j j₂ β)) a b =
          ((E_j j₁)ᴴ * ((sk.v (e_fib j₁ a).1)ᴴ * X * sk.v (e_fib j₂ b).1) * (E_j j₂)) α β := by
    intro j₁ j₂ X α β a b
    let M₁ := sk.v (e_fib j₁ a).1 * E_j j₁
    let M₂ := sk.v (e_fib j₂ b).1 * E_j j₂
    have h1 : ((V_j j₁ α)ᴴ * X * (V_j j₂ β)) a b = (M₁ᴴ * X * M₂) α β := by
      change (∑ k : Fin N, (∑ i : Fin N, star (M₁ i α) * X i k) * M₂ k β) =
        (∑ k : Fin N, (∑ i : Fin N, star (M₁ i α) * X i k) * M₂ k β)
      rfl
    have h2 : M₁ᴴ * X * M₂ =
        (E_j j₁)ᴴ * ((sk.v (e_fib j₁ a).1)ᴴ * X * sk.v (e_fib j₂ b).1) * (E_j j₂) := by
      dsimp [M₁, M₂]
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, h2]
  have hVj_X_Vj : ∀ (j : Fin m_z) {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      ∀ α β : Fin (m_mult_j j + 1),
        (V_j j α)ᴴ * X * (V_j j β) =
          if α = β then Matrix.of (μ_entry j X) else 0 := by
    intro j X hX α β
    ext a b
    rw [hVj_entry_formula, hvrXvr_eq j hX a b, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, (hEj_props j).2.2, (hEj_props j).1]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp [hαβ, Matrix.one_apply_ne hαβ]
  have hVj_orth : ∀ (j : Fin m_z) (α β : Fin (m_mult_j j + 1)),
      (V_j j α)ᴴ * (V_j j β) = if α = β then 1 else 0 := by
    intro j α β
    have h1 := hVj_X_Vj j h𝒜.one_mem α β
    rw [Matrix.mul_one] at h1
    rw [h1]
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte]
      ext a b
      simp only [Matrix.of_apply, μ_entry, Matrix.mul_one]
      by_cases hab : a = b
      · subst hab
        have hra : sk.rep (e_fib j a).1 = cOf j := (Finset.mem_filter.mp (e_fib j a).2).2
        rw [sk.vH_v, hra]
        have htr_ne : Matrix.trace (sk.p (cOf j)) ≠ 0 := by
          intro h0
          have hpos := hrkj_pos j
          have hrk := (sk.p_min (cOf j)).1.2.trace_re_eq_rank
          rw [h0, Complex.zero_re] at hrk
          have hz : rk_j j = 0 := Nat.cast_eq_zero.mp hrk.symm
          omega
        rw [div_self htr_ne, Matrix.one_apply_eq]
      · have hne_r : (e_fib j a).1 ≠ (e_fib j b).1 :=
          fun h => hab (e_fib j |>.injective (Subtype.ext h))
        have hv0 : (sk.v (e_fib j a).1)ᴴ * sk.v (e_fib j b).1 = 0 := by
          calc
            (sk.v (e_fib j a).1)ᴴ * sk.v (e_fib j b).1
                = (sk.p (e_fib j a).1 * sk.v (e_fib j a).1)ᴴ *
                    (sk.p (e_fib j b).1 * sk.v (e_fib j b).1) := by
                  rw [sk.p_v, sk.p_v]
            _ = (sk.v (e_fib j a).1)ᴴ *
                  (sk.p (e_fib j a).1 * sk.p (e_fib j b).1) * sk.v (e_fib j b).1 := by
                  rw [conjTranspose_mul, (sk.p_min _).1.2.1.eq]; simp [Matrix.mul_assoc]
            _ = 0 := by rw [sk.p_mul]; simp [hne_r]
        rw [hv0, trace_zero, zero_div, Matrix.one_apply_ne hab]
    · simp [hαβ]
  -- Cross-block orthogonality: for `j₁ ≠ j₂` and `X ∈ 𝒜`, `(V_j j₁ α)ᴴ * X * (V_j j₂ β) = 0`!
  have hVj_cross : ∀ {j₁ j₂ : Fin m_z}, j₁ ≠ j₂ →
      ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      ∀ (α : Fin (m_mult_j j₁ + 1)) (β : Fin (m_mult_j j₂ + 1)),
        (V_j j₁ α)ᴴ * X * (V_j j₂ β) = 0 := by
    intro j₁ j₂ hne X hX α β
    ext a b
    have hzero : (sk.v (e_fib j₁ a).1)ᴴ * X * sk.v (e_fib j₂ b).1 = 0 := by
      let r₁ := (e_fib j₁ a).1
      let r₂ := (e_fib j₂ b).1
      have hrep_ne : sk.rep r₁ ≠ sk.rep r₂ := by
        have h1 : sk.rep r₁ = cOf j₁ := (Finset.mem_filter.mp (e_fib j₁ a).2).2
        have h2 : sk.rep r₂ = cOf j₂ := (Finset.mem_filter.mp (e_fib j₂ b).2).2
        rw [h1, h2]
        exact fun hc => hne (e_z.injective (Subtype.ext hc))
      have hvrH : (sk.v r₁)ᴴ = (sk.v r₁)ᴴ * sk.p r₁ := by
        have h := congrArg Matrix.conjTranspose (sk.p_v r₁)
        rw [conjTranspose_mul, (sk.p_min r₁).1.2.1.eq] at h; exact h.symm
      calc
        (sk.v r₁)ᴴ * X * sk.v r₂
            = (sk.v r₁)ᴴ * (sk.p r₁ * X * sk.p r₂) * sk.v r₂ := by
              conv_lhs => rw [hvrH, ← sk.p_v r₂]
              simp [Matrix.mul_assoc]
        _ = 0 := by rw [sk.block_zero hX r₁ r₂ hrep_ne]; simp
    rw [hVj_entry_formula, hzero]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  -- Sum over `α : Fin (m_mult_j j + 1)` of `(V_j j α) * M * (V_j j α)ᴴ`!
  have hVj_sum_conj : ∀ (j : Fin m_z) (M : Matrix (Fin (d_j j)) (Fin (d_j j)) ℂ),
      (∑ α : Fin (m_mult_j j + 1), (V_j j α) * M * (V_j j α)ᴴ) =
        ∑ a : Fin (d_j j), ∑ b : Fin (d_j j),
          M a b • (sk.v (e_fib j a).1 * sk.p (cOf j) * (sk.v (e_fib j b).1)ᴴ) := by
    intro j M
    let G : Fin (d_j j) → Matrix (Fin N) (Fin (m_mult_j j + 1)) ℂ :=
      fun a => sk.v (e_fib j a).1 * E_j j
    have hEE : ∀ a b : Fin (d_j j),
        (G a) * (G b)ᴴ = sk.v (e_fib j a).1 * sk.p (cOf j) * (sk.v (e_fib j b).1)ᴴ := by
      intro a b
      dsimp [G]
      rw [conjTranspose_mul]
      calc
        (sk.v (e_fib j a).1 * E_j j) * ((E_j j)ᴴ * (sk.v (e_fib j b).1)ᴴ)
            = sk.v (e_fib j a).1 * (E_j j * (E_j j)ᴴ) * (sk.v (e_fib j b).1)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = sk.v (e_fib j a).1 * sk.p (cOf j) * (sk.v (e_fib j b).1)ᴴ := by
              rw [(hEj_props j).2.1]
    simp_rw [← hEE]
    have hV_eq_G : ∀ α i a, V_j j α i a = G a i α := fun _ _ _ => rfl
    ext i₁ i₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      conjTranspose_apply, hV_eq_G]
    conv_lhs =>
      arg 2; ext α
      rw [Finset.sum_congr rfl (fun b _ => Finset.sum_mul _ _ _)]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  let P_cent : Fin m_z → Matrix (Fin N) (Fin N) ℂ := fun j => ∑ r ∈ fiber j, sk.p r
  have hVj_sum_one : ∀ j : Fin m_z,
      (∑ α : Fin (m_mult_j j + 1), (V_j j α) * (V_j j α)ᴴ) = P_cent j := by
    intro j
    have h1 := hVj_sum_conj j 1
    simp only [Matrix.mul_one] at h1
    rw [h1]
    have hdiag_a : ∀ a : Fin (d_j j),
        (∑ b : Fin (d_j j), (1 : Matrix (Fin (d_j j)) (Fin (d_j j)) ℂ) a b •
          (sk.v (e_fib j a).1 * sk.p (cOf j) * (sk.v (e_fib j b).1)ᴴ)) =
        sk.p (e_fib j a).1 := by
      intro a
      rw [Finset.sum_eq_single a]
      · have hra : sk.rep (e_fib j a).1 = cOf j := (Finset.mem_filter.mp (e_fib j a).2).2
        rw [Matrix.one_apply_eq, one_smul, ← hra, sk.v_p, sk.v_vH]
      · intro b _ hba
        rw [Matrix.one_apply_ne (Ne.symm hba), zero_smul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
    simp_rw [hdiag_a]
    dsimp [P_cent]
    rw [e_fib j |>.sum_comp (fun x => sk.p x.1)]
    exact Finset.sum_coe_sort (fiber j) sk.p
  have hVj_sum_X : ∀ (j : Fin m_z) {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      (∑ α : Fin (m_mult_j j + 1),
        (V_j j α) * ((V_j j 0)ᴴ * X * (V_j j 0)) * (V_j j α)ᴴ) =
      ∑ r ∈ fiber j, ∑ s ∈ fiber j, sk.p r * X * sk.p s := by
    intro j X hX
    have hM0 : (V_j j 0)ᴴ * X * (V_j j 0) = Matrix.of (μ_entry j X) := by
      rw [hVj_X_Vj j hX 0 0]; simp only [↓reduceIte]
    rw [hM0, hVj_sum_conj]
    have hterm_ab : ∀ a b : Fin (d_j j),
        (Matrix.of (μ_entry j X)) a b •
          (sk.v (e_fib j a).1 * sk.p (cOf j) * (sk.v (e_fib j b).1)ᴴ) =
        sk.p (e_fib j a).1 * X * sk.p (e_fib j b).1 := by
      intro a b
      rw [Matrix.of_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hvrXvr_eq j hX a b]
      calc
        sk.v (e_fib j a).1 * ((sk.v (e_fib j a).1)ᴴ * X * sk.v (e_fib j b).1) *
            (sk.v (e_fib j b).1)ᴴ
            = (sk.v (e_fib j a).1 * (sk.v (e_fib j a).1)ᴴ) * X *
                (sk.v (e_fib j b).1 * (sk.v (e_fib j b).1)ᴴ) := by simp [Matrix.mul_assoc]
        _ = sk.p (e_fib j a).1 * X * sk.p (e_fib j b).1 := by rw [sk.v_vH, sk.v_vH]
    simp_rw [hterm_ab]
    rw [e_fib j |>.sum_comp (fun x => ∑ b : Fin (d_j j), sk.p x.1 * X * sk.p (e_fib j b).1)]
    rw [Finset.sum_coe_sort (fiber j) (fun r => ∑ b : Fin (d_j j), sk.p r * X * sk.p (e_fib j b).1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [e_fib j |>.sum_comp (fun y => sk.p r * X * sk.p y.1)]
    exact Finset.sum_coe_sort (fiber j) (fun s => sk.p r * X * sk.p s)
  -- Assemble the `m_z` blocks (`m_z ≥ 1`) into a `BlockTree` by induction on `k < m_z`!
  let W_block : ∀ j : Fin m_z, Matrix (Fin N) (Fin (repeatDim (d_j j) (m_mult_j j))) ℂ :=
    fun j => hcatRepeat (m_mult_j j) (V_j j)
  have hW_block_mul_conj : ∀ j : Fin m_z,
      (W_block j) * (W_block j)ᴴ = P_cent j := by
    intro j; dsimp [W_block]; rw [hcatRepeat_mul_conj, hVj_sum_one]
  have hW_block_diag : ∀ (j : Fin m_z) {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      (W_block j)ᴴ * X * (W_block j) =
        repeatMat (m_mult_j j) ((V_j j 0)ᴴ * X * (V_j j 0)) := by
    intro j X hX
    dsimp [W_block]
    refine hcatRepeat_conj_mul_self (m_mult_j j) (V_j j) (hVj_orth j) X fun α β => ?_
    rw [hVj_X_Vj j hX α β, hVj_X_Vj j hX 0 0]
    simp only [↓reduceIte]
  have hW_block_cross : ∀ {j₁ j₂ : Fin m_z}, j₁ ≠ j₂ →
      ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
        (W_block j₁)ᴴ * X * (W_block j₂) = 0 := by
    intro j₁ j₂ hne X hX
    dsimp [W_block]
    have haux1 : ∀ (M : Matrix (Fin (d_j j₁)) (Fin N) ℂ) (k₂ : ℕ)
        (U₂ : Fin (k₂ + 1) → Matrix (Fin N) (Fin (d_j j₂)) ℂ),
        (∀ β, M * (U₂ β) = 0) → M * (hcatRepeat k₂ U₂) = 0 := by
      intro M k₂
      induction k₂ with
      | zero => intro U₂ hU; exact hU 0
      | succ k₂ ih₂ =>
        intro U₂ hU
        ext a q
        change (∑ x : Fin N, M a x * hcatMat (U₂ 0) (hcatRepeat k₂ (fun β => U₂ β.succ)) x q) = 0
        rw [← finSumFinEquiv.apply_symm_apply q]
        rcases finSumFinEquiv.symm q with b₁ | b₂
        · have h0 := congrFun (congrFun (hU 0) a) b₁
          simpa [hcatMat, Matrix.mul_apply] using h0
        · have h0 := congrFun (congrFun (ih₂ (fun β => U₂ β.succ) (fun β => hU β.succ)) a) b₂
          simpa [hcatMat, Matrix.mul_apply] using h0
    have haux2 : ∀ (k₁ : ℕ) (U₁ : Fin (k₁ + 1) → Matrix (Fin N) (Fin (d_j j₁)) ℂ),
        (∀ α β, (U₁ α)ᴴ * X * (V_j j₂ β) = 0) →
        (hcatRepeat k₁ U₁)ᴴ * X * (hcatRepeat (m_mult_j j₂) (V_j j₂)) = 0 := by
      intro k₁
      induction k₁ with
      | zero =>
        intro U₁ hU
        exact haux1 ((U₁ 0)ᴴ * X) (m_mult_j j₂) (V_j j₂) (fun β => hU 0 β)
      | succ k₁ ih₁ =>
        intro U₁ hU
        let Z := hcatRepeat (m_mult_j j₂) (V_j j₂)
        change ((hcatMat (U₁ 0) (hcatRepeat k₁ (fun α => U₁ α.succ)))ᴴ * X) * Z = 0
        ext p q
        change (∑ y : Fin N,
            (∑ x : Fin N, star (hcatMat (U₁ 0) (hcatRepeat k₁ (fun α => U₁ α.succ)) x p) * X x y) *
              Z y q) = 0
        rw [← finSumFinEquiv.apply_symm_apply p]
        rcases finSumFinEquiv.symm p with a₁ | a₂
        · have h0_mat := haux1 ((U₁ 0)ᴴ * X) (m_mult_j j₂) (V_j j₂) (fun β => hU 0 β)
          have h0 := congrFun (congrFun h0_mat a₁) q
          simpa [Z, hcatMat, Matrix.mul_apply, conjTranspose_apply] using h0
        · have h0_mat := ih₁ (fun α => U₁ α.succ) (fun α β => hU α.succ β)
          have h0 := congrFun (congrFun h0_mat a₂) q
          simpa [Z, hcatMat, Matrix.mul_apply, conjTranspose_apply] using h0
    exact haux2 (m_mult_j j₁) (V_j j₁) fun α β => hVj_cross hne hX α β
  -- Build the prefix tree for indices `0, ..., t` (`t < m_z`)
  have hprefix : ∀ (t : ℕ) (ht : t < m_z),
      ∃ (T : BlockTree)
        (idxEquiv : T.LeafIdx ≃ { j : Fin m_z // j.1 ≤ t })
        (W : Matrix (Fin N) (Fin T.fullDim) ℂ),
        T.compDim = (∑ j ∈ Finset.univ.filter (fun j : Fin m_z => j.1 ≤ t), d_j j) ∧
        (∀ ℓ : T.LeafIdx, T.leafDim ℓ = d_j (idxEquiv ℓ).1 ∧
          T.leafMult ℓ = m_mult_j (idxEquiv ℓ).1 + 1) ∧
        W * Wᴴ = (∑ j ∈ Finset.univ.filter (fun j : Fin m_z => j.1 ≤ t), P_cent j) ∧
        (∃ V_leaf : ∀ ℓ : T.LeafIdx, Matrix (Fin N) (Fin (T.leafDim ℓ)) ℂ,
          (∀ ℓ : T.LeafIdx, (V_leaf ℓ)ᴴ * (V_leaf ℓ) = 1) ∧
          (∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
            Wᴴ * X * W = T.evalFull (fun ℓ => (V_leaf ℓ)ᴴ * X * (V_leaf ℓ))) ∧
          (∀ (ℓ : T.LeafIdx) (hcast : T.leafDim ℓ = d_j (idxEquiv ℓ).1),
            ∃ V_all : Fin (T.leafMult ℓ) → Matrix (Fin N) (Fin (T.leafDim ℓ)) ℂ,
              (∀ α β : Fin (T.leafMult ℓ), (V_all α)ᴴ * (V_all β) = if α = β then 1 else 0) ∧
              (∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
                ∀ α : Fin (T.leafMult ℓ),
                  (V_all α)ᴴ * X * (V_all α) = (V_leaf ℓ)ᴴ * X * (V_leaf ℓ)) ∧
              (∑ α : Fin (T.leafMult ℓ), (V_all α) * (V_all α)ᴴ = P_cent (idxEquiv ℓ).1) ∧
              (∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
                (∑ α : Fin (T.leafMult ℓ),
                  (V_all α) * ((V_leaf ℓ)ᴴ * X * (V_leaf ℓ)) * (V_all α)ᴴ) =
                ∑ r ∈ fiber (idxEquiv ℓ).1, ∑ s ∈ fiber (idxEquiv ℓ).1, sk.p r * X * sk.p s))) := by
    intro t
    induction t with
    | zero =>
      intro ht
      let j₀ : Fin m_z := ⟨0, ht⟩
      let T₀ : BlockTree := BlockTree.leaf (d_j j₀) (m_mult_j j₀) (hdj_pos j₀)
      have hfilt0 : Finset.univ.filter (fun j : Fin m_z => j.1 ≤ 0) = {j₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => by subst h; exact le_refl 0⟩
      let e₀ : T₀.LeafIdx ≃ { j : Fin m_z // j.1 ≤ 0 } :=
        { toFun := fun _ => ⟨j₀, le_refl 0⟩
          invFun := fun _ => ()
          left_inv := fun u => by cases u; rfl
          right_inv := fun ⟨j, hj⟩ => by
            apply Subtype.ext
            dsimp [j₀]
            exact Fin.ext (Nat.eq_zero_of_le_zero hj).symm }
      refine ⟨T₀, e₀, W_block j₀, ?_, ?_, ?_, ?_⟩
      · rw [hfilt0, Finset.sum_singleton]; rfl
      · intro ℓ; cases ℓ; exact ⟨rfl, rfl⟩
      · rw [hfilt0, Finset.sum_singleton]; exact hW_block_mul_conj j₀
      · refine ⟨fun _ => V_j j₀ 0, ?_,
          fun {X} hX => hW_block_diag j₀ hX, fun ℓ _ => ?_⟩
        · intro ℓ; cases ℓ
          change (V_j j₀ 0)ᴴ * (V_j j₀ 0) = 1
          simpa using hVj_orth j₀ 0 0
        · cases ℓ
          dsimp [T₀, BlockTree.leafDim, BlockTree.leafMult]
          refine ⟨V_j j₀, hVj_orth j₀, fun {X} hX α => ?_, hVj_sum_one j₀,
            fun {X} hX => hVj_sum_X j₀ hX⟩
          have hα : (V_j j₀ α)ᴴ * X * (V_j j₀ α) = Matrix.of (μ_entry j₀ X) := by
            rw [hVj_X_Vj j₀ hX α α]; simp only [↓reduceIte]
          have h0 : (V_j j₀ 0)ᴴ * X * (V_j j₀ 0) = Matrix.of (μ_entry j₀ X) := by
            rw [hVj_X_Vj j₀ hX 0 0]; simp only [↓reduceIte]
          exact hα.trans h0.symm
    | succ t ih =>
      intro ht
      have ht_prev : t < m_z := Nat.lt_of_succ_lt ht
      rcases ih ht_prev with
        ⟨T_L, e_L, W_L, hcomp_L, hleaf_L, hWW_L, V_leaf_L, hViso_L, hW_diag_L, hVall_L⟩
      let j_R : Fin m_z := ⟨t + 1, ht⟩
      let T_R : BlockTree := BlockTree.leaf (d_j j_R) (m_mult_j j_R) (hdj_pos j_R)
      let T : BlockTree := BlockTree.node T_L T_R
      have hfilt_split : Finset.univ.filter (fun j : Fin m_z => j.1 ≤ t + 1) =
          insert j_R (Finset.univ.filter (fun j : Fin m_z => j.1 ≤ t)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          by_cases hjeq : j.1 = t + 1
          · exact Or.inl (Fin.ext hjeq)
          · exact Or.inr (by omega)
        · rintro (rfl | hj)
          · exact le_refl _
          · omega
      have hjR_not_in : j_R ∉ Finset.univ.filter (fun j : Fin m_z => j.1 ≤ t) := by
        simp [j_R]
      let e_T_raw : (T_L.LeafIdx ⊕ Unit) ≃ { j : Fin m_z // j.1 ≤ t + 1 } :=
        { toFun := fun s =>
            match s with
            | Sum.inl i => ⟨(e_L i).1, Nat.le_succ_of_le (e_L i).2⟩
            | Sum.inr _ => ⟨j_R, le_refl _⟩
          invFun := fun ⟨j, _⟩ =>
            if hlt : j.1 ≤ t then Sum.inl (e_L.symm ⟨j, hlt⟩) else Sum.inr ()
          left_inv := by
            rintro (i | u)
            · change (if hlt : (e_L i).1.1 ≤ t then
                  Sum.inl (e_L.symm ⟨(e_L i).1, hlt⟩) else Sum.inr ()) = Sum.inl i
              split
              · simp
              · next hnot => exact False.elim (hnot (e_L i).2)
            · cases u
              change (if hlt : j_R.1 ≤ t then
                  Sum.inl (e_L.symm ⟨j_R, hlt⟩) else Sum.inr ()) = Sum.inr ()
              split
              · next hlt => dsimp [j_R] at hlt; omega
              · rfl
          right_inv := by
            rintro ⟨j, hj⟩
            by_cases hlt : j.1 ≤ t
            · have hinv : (if h : j.1 ≤ t then Sum.inl (e_L.symm ⟨j, h⟩) else Sum.inr ()) =
                  Sum.inl (e_L.symm ⟨j, hlt⟩) := by
                split
                · rfl
                · next hnot => exact False.elim (hnot hlt)
              change (match (if h : j.1 ≤ t then Sum.inl (e_L.symm ⟨j, h⟩) else Sum.inr ()) with
                | Sum.inl i => (⟨(e_L i).1, Nat.le_succ_of_le (e_L i).2⟩ :
                    { j : Fin m_z // j.1 ≤ t + 1 })
                | Sum.inr _ => ⟨j_R, le_refl _⟩) = ⟨j, hj⟩
              rw [hinv]
              simp
            · have hinv : (if h : j.1 ≤ t then Sum.inl (e_L.symm ⟨j, h⟩) else Sum.inr ()) =
                  Sum.inr () := by
                split
                · next h => exact False.elim (hlt h)
                · rfl
              change (match (if h : j.1 ≤ t then Sum.inl (e_L.symm ⟨j, h⟩) else Sum.inr ()) with
                | Sum.inl i => (⟨(e_L i).1, Nat.le_succ_of_le (e_L i).2⟩ :
                    { j : Fin m_z // j.1 ≤ t + 1 })
                | Sum.inr _ => ⟨j_R, le_refl _⟩) = ⟨j, hj⟩
              rw [hinv]
              apply Subtype.ext
              exact Fin.ext (by dsimp [j_R]; omega) }
      let e_T : T.LeafIdx ≃ { j : Fin m_z // j.1 ≤ t + 1 } := e_T_raw
      let W : Matrix (Fin N) (Fin T.fullDim) ℂ := hcatMat W_L (W_block j_R)
      -- Orthogonality between `W_L` and `W_block j_R` through any `X ∈ 𝒜`!
      have hWL_cross : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
          W_Lᴴ * X * (W_block j_R) = 0 ∧ (W_block j_R)ᴴ * X * W_L = 0 := by
        intro X hX
        have heval1 : ∀ (T' : BlockTree),
            T'.evalFull (fun ℓ => (1 : Matrix (Fin (T'.leafDim ℓ)) (Fin (T'.leafDim ℓ)) ℂ)) = 1 := by
          intro T'
          induction T' with
          | leaf d m_m _ =>
            change repeatMat m_m (1 : Matrix (Fin d) (Fin d) ℂ) = 1
            induction m_m with
            | zero => rfl
            | succ m_m ihm =>
              change (1 : Matrix (Fin d) (Fin d) ℂ) ⊕ₘ repeatMat m_m 1 = 1
              rw [ihm, matDirectSum_one]
          | node A B ihA ihB =>
            change A.evalFull (fun _ => 1) ⊕ₘ B.evalFull (fun _ => 1) = 1
            rw [ihA, ihB, matDirectSum_one]
        have hWL_iso : W_Lᴴ * W_L = 1 := by
          have h1 := hW_diag_L h𝒜.one_mem
          simp only [Matrix.mul_one, hViso_L] at h1
          rw [h1, heval1]
        have hWL_proj : (W_L * W_Lᴴ) * W_L = W_L := by
          rw [Matrix.mul_assoc, hWL_iso, Matrix.mul_one]
        have hWR_iso : (W_block j_R)ᴴ * (W_block j_R) = 1 := by
          have h1 := hW_block_diag j_R h𝒜.one_mem
          have hV0 : (V_j j_R 0)ᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) * (V_j j_R 0) = 1 := by
            rw [Matrix.mul_one]; simpa using hVj_orth j_R 0 0
          rw [Matrix.mul_one] at h1
          rw [hV0] at h1
          rw [h1]
          exact heval1 T_R
        have hWR_proj : (P_cent j_R) * (W_block j_R) = W_block j_R := by
          rw [← hW_block_mul_conj j_R, Matrix.mul_assoc, hWR_iso, Matrix.mul_one]
        have hP_block_zero : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin m_z => j.1 ≤ t),
            P_cent j₁ * X * P_cent j_R = 0 ∧ P_cent j_R * X * P_cent j₁ = 0 := by
          intro j₁ hj₁
          have hne : j₁ ≠ j_R := fun h => hjR_not_in (h ▸ hj₁)
          dsimp [P_cent]
          refine ⟨?_, ?_⟩
          · rw [Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_eq_zero fun r₁ hr₁ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_eq_zero fun r₂ hr₂ => ?_
            have hrep_ne : sk.rep r₁ ≠ sk.rep r₂ := by
              rw [(Finset.mem_filter.mp hr₁).2, (Finset.mem_filter.mp hr₂).2]
              exact fun hc => hne (e_z.injective (Subtype.ext hc))
            exact sk.block_zero hX r₁ r₂ hrep_ne
          · rw [Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_eq_zero fun r₂ hr₂ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_eq_zero fun r₁ hr₁ => ?_
            have hrep_ne : sk.rep r₂ ≠ sk.rep r₁ := by
              rw [(Finset.mem_filter.mp hr₂).2, (Finset.mem_filter.mp hr₁).2]
              exact fun hc => hne.symm (e_z.injective (Subtype.ext hc))
            exact sk.block_zero hX r₂ r₁ hrep_ne
        have hWL_H : (W_L * W_Lᴴ)ᴴ = W_L * W_Lᴴ := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
        have hPR_H : (P_cent j_R)ᴴ = P_cent j_R := by
          dsimp [P_cent]; rw [conjTranspose_sum]
          exact Finset.sum_congr rfl fun r _ => (sk.p_min r).1.2.1.eq
        refine ⟨?_, ?_⟩
        · conv_lhs => rw [← hWL_proj, ← hWR_proj]
          rw [conjTranspose_mul, hWL_H]
          calc
            W_Lᴴ * (W_L * W_Lᴴ) * X * (P_cent j_R * W_block j_R)
                = W_Lᴴ * ((W_L * W_Lᴴ) * X * P_cent j_R) * W_block j_R := by
                  simp [Matrix.mul_assoc]
            _ = 0 := by
                  rw [hWW_L, Matrix.sum_mul, Matrix.sum_mul]
                  rw [Finset.sum_eq_zero (fun j₁ hj₁ => (hP_block_zero j₁ hj₁).1)]
                  simp
        · conv_lhs => rw [← hWL_proj, ← hWR_proj]
          rw [conjTranspose_mul, hPR_H]
          calc
            (W_block j_R)ᴴ * P_cent j_R * X * ((W_L * W_Lᴴ) * W_L)
                = (W_block j_R)ᴴ * (P_cent j_R * X * (W_L * W_Lᴴ)) * W_L := by
                  simp [Matrix.mul_assoc]
            _ = 0 := by
                  rw [hWW_L, Matrix.mul_sum]
                  rw [Finset.sum_eq_zero (fun j₁ hj₁ => (hP_block_zero j₁ hj₁).2)]
                  simp
      refine ⟨T, e_T, W, ?_, ?_, ?_, ?_⟩
      · rw [hfilt_split, Finset.sum_insert hjR_not_in, ← hcomp_L, add_comm]
        rfl
      · rintro (i | u)
        · exact hleaf_L i
        · cases u; exact ⟨rfl, rfl⟩
      · have hW_mul : W * Wᴴ = W_L * W_Lᴴ + (W_block j_R) * (W_block j_R)ᴴ :=
          hcatMat_mul_conj W_L (W_block j_R)
        rw [hW_mul, hWW_L, hW_block_mul_conj, hfilt_split,
            Finset.sum_insert hjR_not_in, add_comm]
      · let V_leaf_T : ∀ ℓ : T.LeafIdx, Matrix (Fin N) (Fin (T.leafDim ℓ)) ℂ := fun ℓ =>
          match ℓ with
          | Sum.inl i => V_leaf_L i
          | Sum.inr _ => V_j j_R 0
        refine ⟨V_leaf_T, ?_, ?_, ?_⟩
        · rintro (i | u)
          · exact hViso_L i
          · cases u
            change (V_j j_R 0)ᴴ * (V_j j_R 0) = 1
            simpa using hVj_orth j_R 0 0
        · intro X hX
          rcases hWL_cross hX with ⟨h12, h21⟩
          have hW_conj : Wᴴ * X * W =
              (W_Lᴴ * X * W_L) ⊕ₘ ((W_block j_R)ᴴ * X * (W_block j_R)) :=
            hcatMat_conj_mul_hcatMat W_L (W_block j_R) X h12 h21
          rw [hW_conj, hW_diag_L hX, hW_block_diag j_R hX]
          rfl
        · rintro (i | u) hcast
          · exact hVall_L i hcast
          · cases u
            dsimp [T, T_R, V_leaf_T, BlockTree.leafDim, BlockTree.leafMult]
            refine ⟨V_j j_R, hVj_orth j_R, fun {X} hX α => ?_, hVj_sum_one j_R,
              fun {X} hX => hVj_sum_X j_R hX⟩
            have hα : (V_j j_R α)ᴴ * X * (V_j j_R α) = Matrix.of (μ_entry j_R X) := by
              rw [hVj_X_Vj j_R hX α α]; simp only [↓reduceIte]
            have h0 : (V_j j_R 0)ᴴ * X * (V_j j_R 0) = Matrix.of (μ_entry j_R X) := by
              rw [hVj_X_Vj j_R hX 0 0]; simp only [↓reduceIte]
            exact hα.trans h0.symm
  -- Instantiate at `t = m_z - 1` (`m_z - 1 < m_z` since `0 < m_z`)!
  have hlast_lt : m_z - 1 < m_z := Nat.sub_lt hmz_pos Nat.one_pos
  rcases hprefix (m_z - 1) hlast_lt with
    ⟨T, idxEquiv_sub, W, hcomp_T, hleaf_T, hWW_T, V_leaf, hViso, hW_diag, hVall_ex⟩
  have hfilt_univ : Finset.univ.filter (fun j : Fin m_z => j.1 ≤ m_z - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfilt_univ] at hcomp_T hWW_T
  -- Show `∑ j, P_cent j = 1` and `∑ j, d_j j = sk.m`!
  have hbu_fib : Finset.univ.biUnion fiber = Finset.univ := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fiber,
      Finset.mem_filter, cOf]
    have hmemR : sk.rep r ∈ Reps := Finset.mem_image_of_mem sk.rep (Finset.mem_univ r)
    exact ⟨e_z.symm ⟨sk.rep r, hmemR⟩, by simp⟩
  have hdisj_fib : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m_z))) fiber := by
    intro j₁ _ j₂ _ hne s hs₁ hs₂ x hx
    have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
    have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
    exact False.elim (hne (e_z.injective (Subtype.ext (h1.symm.trans h2))))
  have hP_cent_sum : ∑ j : Fin m_z, P_cent j = 1 := by
    dsimp [P_cent]
    rw [← Finset.sum_biUnion hdisj_fib, hbu_fib, sk.p_sum]
  rw [hP_cent_sum] at hWW_T
  have hcomp_eq_m : T.compDim = sk.m := by
    rw [hcomp_T]
    dsimp [d_j]
    rw [← Finset.card_biUnion hdisj_fib, hbu_fib, Finset.card_univ, Fintype.card_fin]
  -- Show `Wᴴ * W = 1` and `T.fullDim = N`!
  have hWhW_T : Wᴴ * W = 1 := by
    have h1 := hW_diag h𝒜.one_mem
    simp only [Matrix.mul_one, hViso] at h1
    rw [h1]
    have heval1 : ∀ (T' : BlockTree),
        T'.evalFull (fun ℓ => (1 : Matrix (Fin (T'.leafDim ℓ)) (Fin (T'.leafDim ℓ)) ℂ)) = 1 := by
      intro T'
      induction T' with
      | leaf d m_m _ =>
        change repeatMat m_m (1 : Matrix (Fin d) (Fin d) ℂ) = 1
        induction m_m with
        | zero => rfl
        | succ m_m ihm =>
          change (1 : Matrix (Fin d) (Fin d) ℂ) ⊕ₘ repeatMat m_m 1 = 1
          rw [ihm, matDirectSum_one]
      | node A B ihA ihB =>
        change A.evalFull (fun _ => 1) ⊕ₘ B.evalFull (fun _ => 1) = 1
        rw [ihA, ihB, matDirectSum_one]
    exact heval1 T
  have hfullDim_eq_N : T.fullDim = N := by
    have htr1 : Matrix.trace (Wᴴ * W) = (T.fullDim : ℂ) := by
      rw [hWhW_T]; simp [Matrix.trace]
    have htr2 : Matrix.trace (W * Wᴴ) = (N : ℂ) := by
      rw [hWW_T]; simp [Matrix.trace]
    rw [Matrix.trace_mul_comm] at htr1
    rw [htr1] at htr2
    exact Nat.cast_injective htr2
  -- Extract `V_all ℓ : Fin (T.leafMult ℓ) → Matrix (Fin N) (Fin (T.leafDim ℓ)) ℂ`
  let hVall_spec := fun ℓ : T.LeafIdx => hVall_ex ℓ (hleaf_T ℓ).1
  choose V_all hVall_orth hVall_diag hVall_sum1 hVall_sumX using hVall_spec
  let idxEquiv : T.LeafIdx ≃ Fin m_z :=
    idxEquiv_sub.trans
      { toFun := fun x => x.1
        invFun := fun j => ⟨j, by omega⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  -- Build `compress : CPTPMap N T.compDim` and `recover : CPTPMap T.compDim N`!
  let KrausIdx := Σ ℓ : T.LeafIdx, Fin (T.leafMult ℓ)
  let e_kraus : Fin (Fintype.card KrausIdx) ≃ KrausIdx :=
    (Fintype.equivFin KrausIdx).symm
  let K_comp : KrausIdx → Matrix (Fin T.compDim) (Fin N) ℂ :=
    fun x => (T.compEmbed x.1) * (V_all x.1 x.2)ᴴ
  let K_rec : KrausIdx → Matrix (Fin N) (Fin T.compDim) ℂ :=
    fun x =>
      let c_inv : ℂ := ((Real.sqrt (T.leafMult x.1 : ℝ))⁻¹ : ℝ)
      c_inv • ((V_all x.1 x.2) * (T.compEmbed x.1)ᴴ)
  let compress : CPTPMap N T.compDim :=
    { r := Fintype.card KrausIdx
      K := fun p => K_comp (e_kraus p)
      trace_preserving := by
        rw [e_kraus.sum_comp (fun x : KrausIdx => (K_comp x)ᴴ * (K_comp x))]
        rw [Fintype.sum_sigma]
        have hinner : ∀ ℓ : T.LeafIdx,
            (∑ α : Fin (T.leafMult ℓ),
              (K_comp ⟨ℓ, α⟩)ᴴ * (K_comp ⟨ℓ, α⟩)) =
            P_cent (idxEquiv ℓ) := by
          intro ℓ
          have horth_self : (T.compEmbed ℓ)ᴴ * T.compEmbed ℓ = 1 :=
            T.compEmbed_conj_mul_self ℓ
          have hterm : ∀ α : Fin (T.leafMult ℓ),
              (K_comp ⟨ℓ, α⟩)ᴴ * (K_comp ⟨ℓ, α⟩) =
                (V_all ℓ α) * (V_all ℓ α)ᴴ := by
            intro α
            dsimp [K_comp]
            rw [conjTranspose_mul, conjTranspose_conjTranspose]
            calc
              (V_all ℓ α * (T.compEmbed ℓ)ᴴ) * (T.compEmbed ℓ * (V_all ℓ α)ᴴ)
                  = V_all ℓ α * ((T.compEmbed ℓ)ᴴ * T.compEmbed ℓ) * (V_all ℓ α)ᴴ := by
                    simp [Matrix.mul_assoc]
              _ = V_all ℓ α * (V_all ℓ α)ᴴ := by
                    rw [horth_self, Matrix.mul_one]
          simp_rw [hterm]
          exact hVall_sum1 ℓ
        simp_rw [hinner]
        have hidx_sum : (∑ ℓ : T.LeafIdx, P_cent ↑(idxEquiv_sub ℓ)) = 1 := by
          have hsub_eq : ∀ ℓ : T.LeafIdx, P_cent ↑(idxEquiv_sub ℓ) = P_cent (idxEquiv ℓ) :=
            fun _ => rfl
          simp_rw [hsub_eq]
          rw [idxEquiv.sum_comp P_cent, hP_cent_sum]
        exact hidx_sum }
  let recover : CPTPMap T.compDim N :=
    { r := Fintype.card KrausIdx
      K := fun p => K_rec (e_kraus p)
      trace_preserving := by
        rw [e_kraus.sum_comp (fun x : KrausIdx => (K_rec x)ᴴ * (K_rec x))]
        rw [Fintype.sum_sigma]
        have hinner : ∀ ℓ : T.LeafIdx,
            (∑ α : Fin (T.leafMult ℓ),
              (K_rec ⟨ℓ, α⟩)ᴴ * (K_rec ⟨ℓ, α⟩)) =
            (T.compEmbed ℓ) * (T.compEmbed ℓ)ᴴ := by
          intro ℓ
          have hmult_pos : (0 : ℝ) < (T.leafMult ℓ : ℝ) :=
            Nat.cast_pos.mpr (T.leafMult_pos ℓ)
          let c_inv : ℂ := ((Real.sqrt (T.leafMult ℓ : ℝ))⁻¹ : ℝ)
          have hcinv_conj : ∀ M : Matrix (Fin N) (Fin T.compDim) ℂ,
              (c_inv • M)ᴴ = c_inv • Mᴴ := by
            intro M; dsimp [c_inv]; rw [conjTranspose_smul]; simp
          have hcinv_sq : c_inv * c_inv = (((T.leafMult ℓ : ℝ)⁻¹ : ℝ) : ℂ) := by
            dsimp [c_inv]
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hmult_pos)]
          have hterm : ∀ α : Fin (T.leafMult ℓ),
              (K_rec ⟨ℓ, α⟩)ᴴ * (K_rec ⟨ℓ, α⟩) =
              (((T.leafMult ℓ : ℝ)⁻¹ : ℝ) : ℂ) • ((T.compEmbed ℓ) * (T.compEmbed ℓ)ᴴ) := by
            intro α
            change (c_inv • ((V_all ℓ α) * (T.compEmbed ℓ)ᴴ))ᴴ *
              (c_inv • ((V_all ℓ α) * (T.compEmbed ℓ)ᴴ)) = _
            rw [hcinv_conj, conjTranspose_mul, conjTranspose_conjTranspose,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcinv_sq]
            congr 1
            have hv_self : (V_all ℓ α)ᴴ * V_all ℓ α = 1 := by
              rw [hVall_orth ℓ α α]; simp
            calc
              (T.compEmbed ℓ * (V_all ℓ α)ᴴ) * (V_all ℓ α * (T.compEmbed ℓ)ᴴ)
                  = T.compEmbed ℓ * ((V_all ℓ α)ᴴ * V_all ℓ α) * (T.compEmbed ℓ)ᴴ := by
                    simp [Matrix.mul_assoc]
              _ = T.compEmbed ℓ * (T.compEmbed ℓ)ᴴ := by
                    rw [hv_self, Matrix.mul_one]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          have h1 : (T.leafMult ℓ : ℂ) * (((T.leafMult ℓ : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (ne_of_gt hmult_pos), Complex.ofReal_one]
          rw [h1, one_smul]
        simp_rw [hinner]
        exact T.sum_compEmbed_one }
  have hcompress_eq : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      compress.apply X = T.evalCompWeighted (fun ℓ => (V_leaf ℓ)ᴴ * X * (V_leaf ℓ)) := by
    intro X hX
    unfold CPTPMap.apply
    dsimp [compress]
    rw [e_kraus.sum_comp (fun x : KrausIdx => (K_comp x) * X * (K_comp x)ᴴ)]
    rw [Fintype.sum_sigma]
    have hinner : ∀ ℓ : T.LeafIdx,
        (∑ α : Fin (T.leafMult ℓ),
          (K_comp ⟨ℓ, α⟩) * X * (K_comp ⟨ℓ, α⟩)ᴴ) =
        (T.compEmbed ℓ) * (((T.leafMult ℓ : ℕ) : ℂ) • ((V_leaf ℓ)ᴴ * X * (V_leaf ℓ))) *
          (T.compEmbed ℓ)ᴴ := by
      intro ℓ
      have hterm : ∀ α : Fin (T.leafMult ℓ),
          (K_comp ⟨ℓ, α⟩) * X * (K_comp ⟨ℓ, α⟩)ᴴ =
          (T.compEmbed ℓ) * ((V_leaf ℓ)ᴴ * X * (V_leaf ℓ)) * (T.compEmbed ℓ)ᴴ := by
        intro α
        dsimp [K_comp]
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        calc
          (T.compEmbed ℓ * (V_all ℓ α)ᴴ) * X * (V_all ℓ α * (T.compEmbed ℓ)ᴴ)
              = T.compEmbed ℓ * ((V_all ℓ α)ᴴ * X * V_all ℓ α) * (T.compEmbed ℓ)ᴴ := by
                simp [Matrix.mul_assoc]
          _ = T.compEmbed ℓ * ((V_leaf ℓ)ᴴ * X * V_leaf ℓ) * (T.compEmbed ℓ)ᴴ := by
                rw [hVall_diag ℓ hX α]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hinner]
    exact T.sum_compEmbed_weighted_eq_evalCompWeighted _
  have hround_trip : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, X ∈ 𝒜 →
      recover.apply (compress.apply X) = X := by
    intro X hX
    let C_X := ∑ ℓ' : T.LeafIdx,
      (T.compEmbed ℓ') * (((T.leafMult ℓ' : ℕ) : ℂ) • ((V_leaf ℓ')ᴴ * X * (V_leaf ℓ'))) *
        (T.compEmbed ℓ')ᴴ
    have hcX : compress.apply X = C_X := by
      dsimp [C_X]
      rw [hcompress_eq hX, ← T.sum_compEmbed_weighted_eq_evalCompWeighted]
    rw [hcX]
    unfold CPTPMap.apply
    dsimp [recover]
    rw [e_kraus.sum_comp (fun x : KrausIdx => (K_rec x) * C_X * (K_rec x)ᴴ)]
    rw [Fintype.sum_sigma]
    have hinner : ∀ ℓ : T.LeafIdx,
        (∑ α : Fin (T.leafMult ℓ),
          (K_rec ⟨ℓ, α⟩) * C_X * (K_rec ⟨ℓ, α⟩)ᴴ) =
        ∑ r ∈ fiber (idxEquiv ℓ), ∑ s ∈ fiber (idxEquiv ℓ), sk.p r * X * sk.p s := by
      intro ℓ
      have hmult_pos : (0 : ℝ) < (T.leafMult ℓ : ℝ) :=
        Nat.cast_pos.mpr (T.leafMult_pos ℓ)
      let c_inv : ℂ := ((Real.sqrt (T.leafMult ℓ : ℝ))⁻¹ : ℝ)
      have hcinv_conj : ∀ M : Matrix (Fin N) (Fin T.compDim) ℂ,
          (c_inv • M)ᴴ = c_inv • Mᴴ := by
        intro M; dsimp [c_inv]; rw [conjTranspose_smul]; simp
      have hcinv_sq : c_inv * c_inv = (((T.leafMult ℓ : ℝ)⁻¹ : ℝ) : ℂ) := by
        dsimp [c_inv]
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hmult_pos)]
      have horth_self : (T.compEmbed ℓ)ᴴ * T.compEmbed ℓ = 1 :=
        T.compEmbed_conj_mul_self ℓ
      have hproj_pick : (T.compEmbed ℓ)ᴴ * C_X * (T.compEmbed ℓ) =
          ((T.leafMult ℓ : ℕ) : ℂ) • ((V_leaf ℓ)ᴴ * X * V_leaf ℓ) := by
        dsimp [C_X]
        rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single ℓ]
        · calc
            (T.compEmbed ℓ)ᴴ *
                (T.compEmbed ℓ * (((T.leafMult ℓ : ℕ) : ℂ) • ((V_leaf ℓ)ᴴ * X * V_leaf ℓ)) *
                  (T.compEmbed ℓ)ᴴ) * T.compEmbed ℓ
                = ((T.compEmbed ℓ)ᴴ * T.compEmbed ℓ) *
                    (((T.leafMult ℓ : ℕ) : ℂ) • ((V_leaf ℓ)ᴴ * X * V_leaf ℓ)) *
                    ((T.compEmbed ℓ)ᴴ * T.compEmbed ℓ) := by simp [Matrix.mul_assoc]
            _ = ((T.leafMult ℓ : ℕ) : ℂ) • ((V_leaf ℓ)ᴴ * X * V_leaf ℓ) := by
                  rw [horth_self, Matrix.one_mul, Matrix.mul_one]
        · intro ℓ' _ hne
          have h0 : (T.compEmbed ℓ)ᴴ * T.compEmbed ℓ' = 0 :=
            T.compEmbed_conj_mul_of_ne (Ne.symm hne)
          calc
            (T.compEmbed ℓ)ᴴ *
                (T.compEmbed ℓ' * (((T.leafMult ℓ' : ℕ) : ℂ) • ((V_leaf ℓ')ᴴ * X * V_leaf ℓ')) *
                  (T.compEmbed ℓ')ᴴ) * T.compEmbed ℓ
                = ((T.compEmbed ℓ)ᴴ * T.compEmbed ℓ') *
                    (((T.leafMult ℓ' : ℕ) : ℂ) • ((V_leaf ℓ')ᴴ * X * V_leaf ℓ')) *
                    ((T.compEmbed ℓ')ᴴ * T.compEmbed ℓ) := by simp [Matrix.mul_assoc]
            _ = 0 := by rw [h0]; simp
        · intro hnot; exact False.elim (hnot (Finset.mem_univ ℓ))
      have hterm : ∀ α : Fin (T.leafMult ℓ),
          (K_rec ⟨ℓ, α⟩) * C_X * (K_rec ⟨ℓ, α⟩)ᴴ =
          (V_all ℓ α) * ((V_leaf ℓ)ᴴ * X * V_leaf ℓ) * (V_all ℓ α)ᴴ := by
        intro α
        change (c_inv • (V_all ℓ α * (T.compEmbed ℓ)ᴴ)) * C_X *
          (c_inv • (V_all ℓ α * (T.compEmbed ℓ)ᴴ))ᴴ = _
        rw [hcinv_conj, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcinv_sq]
        have hmid : (V_all ℓ α * (T.compEmbed ℓ)ᴴ) * C_X * (T.compEmbed ℓ * (V_all ℓ α)ᴴ) =
            V_all ℓ α * ((T.compEmbed ℓ)ᴴ * C_X * T.compEmbed ℓ) * (V_all ℓ α)ᴴ := by
          simp [Matrix.mul_assoc]
        rw [hmid, hproj_pick, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        have h1 : (((T.leafMult ℓ : ℝ)⁻¹ : ℝ) : ℂ) * ((T.leafMult ℓ : ℕ) : ℂ) = 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (ne_of_gt hmult_pos), Complex.ofReal_one]
        rw [h1, one_smul]
      simp_rw [hterm]
      exact hVall_sumX ℓ hX
    simp_rw [hinner]
    rw [idxEquiv.sum_comp (fun j => ∑ r ∈ fiber j, ∑ s ∈ fiber j, sk.p r * X * sk.p s)]
    have hdecomp : X = (∑ r : Fin sk.m, sk.p r) * X * (∑ s : Fin sk.m, sk.p s) := by
      rw [sk.p_sum, Matrix.one_mul, Matrix.mul_one]
    conv_rhs => rw [hdecomp, Matrix.sum_mul, Matrix.sum_mul]
    have hrhs_exp : (∑ r : Fin sk.m, sk.p r * X * ∑ s : Fin sk.m, sk.p s) =
        ∑ r : Fin sk.m, ∑ s : Fin sk.m, sk.p r * X * sk.p s :=
      Finset.sum_congr rfl fun r _ => Matrix.mul_sum _ _ _
    rw [hrhs_exp]
    conv_rhs => rw [← hbu_fib, Finset.sum_biUnion hdisj_fib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
    rw [hbu_fib]
    have hrc : sk.rep r = cOf j := (Finset.mem_filter.mp hr).2
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not => ?_
    have hsc : sk.rep s ≠ cOf j :=
      fun h => hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    exact sk.block_zero hX r s fun hrs => hsc (hrs.symm.trans hrc)
  exact ⟨{
    tree := T
    hfullDim := hfullDim_eq_N
    W := W
    hWhW := hWhW_T
    hWWh := hWW_T
    V_leaf := V_leaf
    hV_iso := hViso
    compress := compress
    recover := recover
    unitary_block_eq := hW_diag
    compress_block_eq := hcompress_eq
    round_trip := hround_trip
  }, hcomp_eq_m⟩

/-! ## 5. `S_n`-Invariant Subalgebra `symSubalg d n` and `(n + 1)^{d²}` Polynomial Bound -/

/-- Canonical index equivalence `Fin (d ^ n) ≃ (Fin n → Fin d)` compatible with `matTensorPow`. -/
def tupleEquivPow (d : ℕ) : (n : ℕ) → Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun i => by
        have hi : i.1 < 1 := by simpa [Nat.pow_zero] using i.2
        ext; dsimp; omega
      right_inv := fun f => by funext x; exact Fin.elim0 x }
  | n + 1 =>
    finProdFinEquiv.symm.trans
      (((tupleEquivPow d n).prodCongr (Equiv.refl (Fin d))).trans
        ((Equiv.prodComm (Fin n → Fin d) (Fin d)).trans
          (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d))))

lemma matTensorPow_apply_tuple {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (x y : Fin n → Fin d),
      matTensorPow A n ((tupleEquivPow d n).symm x) ((tupleEquivPow d n).symm y) =
        ∏ t : Fin n, A (x t) (y t)
  | 0, x₁, x₂ => by
    have heq : (tupleEquivPow d 0).symm x₁ = (tupleEquivPow d 0).symm x₂ := rfl
    rw [heq]
    simp [matTensorPow]
  | n + 1, x, y => by
    let px : (Fin n → Fin d) × Fin d :=
      Equiv.prodComm _ _ ((Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).symm x)
    let py : (Fin n → Fin d) × Fin d :=
      Equiv.prodComm _ _ ((Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).symm y)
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
      (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).apply_symm_apply x
    have hy_snoc : Fin.snoc py.1 py.2 = y :=
      (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).apply_symm_apply y
    conv_rhs => rw [← hx_snoc, ← hy_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The permutation-invariant unital `*-`subalgebra `symSubalg d n ⊆ M_{d^n}(ℂ)`. -/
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
      rw [(tupleEquivPow d n).symm.apply_eq_iff_eq, (tupleEquivPow d n).symm.apply_eq_iff_eq]
      constructor
      · intro h; funext t
        have ht := congrFun h (π.symm t)
        simpa using ht
      · intro h; rw [h]
    simp only [Matrix.one_apply, hiff]
  add_mem := fun hX hY π x y => by simp only [Matrix.add_apply]; rw [hX π x y, hY π x y]
  sub_mem := fun hX hY π x y => by simp only [Matrix.sub_apply]; rw [hX π x y, hY π x y]
  smul_mem := by intro c X hX π x y; simp only [Matrix.smul_apply]; rw [hX π x y]
  mul_mem := by
    intro X Y hX hY π x y
    simp only [Matrix.mul_apply]
    let permFun : (Fin n → Fin d) ≃ (Fin n → Fin d) :=
      { toFun := fun f => f ∘ π
        invFun := fun f => f ∘ π.symm
        left_inv := fun f => by funext t; simp
        right_inv := fun f => by funext t; simp }
    let e : Fin (d ^ n) ≃ Fin (d ^ n) :=
      (tupleEquivPow d n).trans (permFun.trans (tupleEquivPow d n).symm)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    let z : Fin n → Fin d := tupleEquivPow d n k
    have hk : k = (tupleEquivPow d n).symm z := ((tupleEquivPow d n).symm_apply_apply k).symm
    have hek : e k = (tupleEquivPow d n).symm (z ∘ π) := rfl
    rw [hek, hk, hX π x z, hY π z y]
  star_mem := fun hX π x y => by simp only [conjTranspose_apply]; rw [hX π y x]

lemma matTensorPow_mem_symSubalg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    matTensorPow A n ∈ symSubalg d n := by
  intro π x y
  rw [matTensorPow_apply_tuple, matTensorPow_apply_tuple]
  exact Equiv.prod_comp π (fun t => A (x t) (y t))

/-- Joint pair-count histogram (type) of `(x, y) : (Fin n → Fin d)²`. -/
def jointType {d n : ℕ} (x y : Fin n → Fin d) : (Fin d × Fin d) → Fin (n + 1) :=
  fun ab =>
    ⟨(Finset.univ.filter (fun t : Fin n => (x t, y t) = ab)).card,
     Nat.lt_succ_of_le (by
       have hle := Finset.card_le_univ (Finset.univ.filter (fun t : Fin n => (x t, y t) = ab))
       simpa [Fintype.card_fin] using hle)⟩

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

/-- **Polynomial-Dimension Unitary Block Compression Theorem on `(ℂ^d)^{⊗ n}`**:
    For every `d ≥ 1` and `n ≥ 0`, `symSubalg d n` admits an explicit
    `UnitaryBlockCompression (symSubalg d n)` whose compressed dimension satisfies
    `1 ≤ C.tree.compDim ≤ (n + 1) ^ (d ^ 2)`. -/
theorem exists_symSubalg_unitary_block_compression (d n : ℕ) (hd : 0 < d) :
    ∃ C : UnitaryBlockCompression (symSubalg d n),
      C.tree.compDim ≤ (n + 1) ^ (d ^ 2) := by
  classical
  have hN : 0 < d ^ n := pow_pos hd n
  rcases exists_starSubalgSkeleton hN (isUnitalStarSubalg_symSubalg d n) with ⟨sk⟩
  rcases exists_starSubalg_unitary_block_compression_of_skeleton
      (isUnitalStarSubalg_symSubalg d n) sk with ⟨C, hcomp_eq⟩
  refine ⟨C, ?_⟩
  rw [hcomp_eq]
  let TypeSpace := (Fin d × Fin d) → Fin (n + 1)
  let evalMap : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] (TypeSpace → ℂ) :=
    { toFun := fun M τ =>
        if h : ∃ p q : Fin (d ^ n),
            jointType (tupleEquivPow d n p) (tupleEquivPow d n q) = τ then
          M h.choose h.choose_spec.choose
        else 0
      map_add' := fun M₁ M₂ => by ext τ; dsimp; split_ifs <;> simp
      map_smul' := fun c M => by ext τ; dsimp; split_ifs <;> simp }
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
  have hlin : LinearIndependent ℂ (fun r : Fin sk.m => evalMap (sk.p r)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r₀
    have hmap : evalMap (∑ r : Fin sk.m, g r • sk.p r) = 0 := by
      rwa [map_sum, Finset.sum_congr rfl (fun r _ => map_smul evalMap (g r) (sk.p r))]
    have hmem : (∑ r : Fin sk.m, g r • sk.p r) ∈ symSubalg d n :=
      (isUnitalStarSubalg_symSubalg d n).sum_mem Finset.univ _ fun r _ =>
        (isUnitalStarSubalg_symSubalg d n).smul_mem (g r) (sk.p_min r).1.1
    have hsum0 := heval_eq_zero hmem hmap
    have hmul0 := congrArg (fun M => sk.p r₀ * M) hsum0
    simp only [Matrix.mul_zero, Matrix.mul_sum, Matrix.mul_smul] at hmul0
    rw [Finset.sum_eq_single r₀] at hmul0
    · rw [sk.p_mul r₀ r₀] at hmul0
      simp only [↓reduceIte] at hmul0
      rcases smul_eq_zero.mp hmul0 with hg0 | hp0
      · exact hg0
      · exact False.elim ((sk.p_min r₀).2.1 hp0)
    · intro r _ hne
      have hne' : r₀ ≠ r := Ne.symm hne
      rw [sk.p_mul r₀ r]
      simp [hne']
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r₀))
  have hcard_le := hlin.fintype_card_le_finrank
  have hfinrank : Module.finrank ℂ (TypeSpace → ℂ) = (n + 1) ^ (d ^ 2) := by
    rw [Module.finrank_pi (R := ℂ)]
    simp only [TypeSpace, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq]
  simpa [Fintype.card_fin, hfinrank] using hcard_le

end CatalystCenterPetz
