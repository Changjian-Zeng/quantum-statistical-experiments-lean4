module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Foundational Quantum Matrix Order, Tensor Products, Partial Trace, and Finite-Kraus CP Maps

This module establishes the self-contained operator-algebraic foundations on finite-dimensional
complex matrix algebras `Matrix idx idx ℂ` required throughout the repository:

1. **Positive Semidefiniteness, Loewner Order, and Strict Positive Definiteness**:
   - `IsPSD A`: conjugate-transpose Hermitian (`A.IsHermitian`) and `0 ≤ (star v ⬝ᵥ A.mulVec v).re`
     for every complex vector `v`;
   - `LoewnerLE A B`: `(B - A).IsHermitian` and `0 ≤ (star v ⬝ᵥ ((B - A).mulVec v)).re` for all `v`;
   - `IsPosDef A`: `A.IsHermitian` and `0 < (star v ⬝ᵥ A.mulVec v).re` for every `v ≠ 0`;
   - Congruence invariance, isometric preservation of strict positive definiteness, partial-order
     laws (reflexivity, transitivity, antisymmetry via polarization), and spectral square roots
     `psdSqrt` via `Matrix.IsHermitian.spectral_theorem`.
2. **Matrix Tensor Products and Right Partial Trace**:
   - Kronecker tensor product `A ⊗ₘ B` on product index types `m × n`, mixed-product identity,
     adjointness, trace multiplicativity, and preservation of `IsPSD` and `IsPosDef`;
   - Right partial trace `partialTraceRight`, trace conservation, and weighted tensor-product
     factorization `Tr_2((I ⊗ M)(A ⊗ B)) = Tr(B M) • A`.
3. **Finite-Kraus Completely Positive Maps and Trace Preservation**:
   - `KrausCPMap d_in d_out`, Schrödinger action `apply`, `ℂ`-linear map packaging `toLinearMap`,
     Heisenberg adjoint `dual`, trace duality `Tr(E Φ(A)) = Tr(Φ*(E) A)`, positivity and
     complete positivity under arbitrary ancilla amplification `amplify`, and trace-preservation
     equivalence `Φ.IsTracePreserving ↔ Φ.dual 1 = 1`;
   - Composition, finite direct sums, weighted partial-trace CP maps `weightedPartialTraceCP`,
     measure-and-prepare residual channels `effectMeasurePrepareCP`, and orthogonal block embeddings.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SchurWeylBlock

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Elementary Matrix Units and Quadratic-Form Identities -/

/-- Elementary matrix unit `|a⟩⟨b|` indexed by `r × c`. -/
def matUnit {r c : Type} [DecidableEq r] [DecidableEq c] (a : r) (b : c) : Matrix r c ℂ :=
  fun i j => if i = a ∧ j = b then 1 else 0

@[simp]
lemma matUnit_apply {r c : Type} [DecidableEq r] [DecidableEq c] (a i : r) (b j : c) :
    matUnit a b i j = if i = a ∧ j = b then 1 else 0 := rfl

lemma matUnit_conjTranspose {r c : Type} [DecidableEq r] [DecidableEq c] (a : r) (b : c) :
    (matUnit a b)ᴴ = matUnit b a := by
  ext i j
  simp only [conjTranspose_apply, matUnit_apply]
  by_cases h : j = a ∧ i = b
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

lemma trace_mul_matUnit {idx : Type} [Fintype idx] [DecidableEq idx]
    (A : Matrix idx idx ℂ) (j i : idx) :
    (A * matUnit j i).trace = A i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matUnit_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro r _ hri
    have hir : r ≠ i := hri
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : k = j ∧ r = i
    · exact absurd h.2 hir
    · simp [h]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma quadForm_conjTranspose_mul_self {m n : Type} [Fintype m] [Fintype n]
    (K : Matrix m n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (Kᴴ * K).mulVec v = star (K.mulVec v) ⬝ᵥ K.mulVec v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul']
  trans (∑ i : m, ∑ j : n, ∑ l : n, star (K i j) * star (v j) * (K i l * v l))
  · trans (∑ j : n, ∑ l : n, ∑ i : m, star (K i j) * star (v j) * (K i l * v l))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · trans (∑ j : n, ∑ i : m, ∑ l : n, star (K i j) * star (v j) * (K i l * v l))
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]

lemma quadForm_conjTranspose_mul_mul {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (M : Matrix m n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (Mᴴ * A * M).mulVec v = star (M.mulVec v) ⬝ᵥ A.mulVec (M.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul']
  trans (∑ j : n, ∑ l : n, ∑ p : m, ∑ q : m,
      star (M q j) * star (v j) * A q p * M p l * v l)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  · symm
    trans (∑ q : m, ∑ j : n, ∑ p : m, ∑ l : n,
        star (M q j) * star (v j) * A q p * M p l * v l)
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      trans (∑ j : n, ∑ q : m, ∑ l : n, ∑ p : m,
          star (M q j) * star (v j) * A q p * M p l * v l)
      · refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      · trans (∑ j : n, ∑ l : n, ∑ q : m, ∑ p : m,
            star (M q j) * star (v j) * A q p * M p l * v l)
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ => Finset.sum_comm

lemma quadForm_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (K : Matrix n m ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (K * A * Kᴴ).mulVec v = star (Kᴴ.mulVec v) ⬝ᵥ A.mulVec (Kᴴ.mulVec v) := by
  have h := quadForm_conjTranspose_mul_mul A (Kᴴ) v
  simpa [conjTranspose_conjTranspose] using h

lemma dotProduct_star_self_re_eq {m : Type} [Fintype m] (w : m → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i : m, Complex.normSq (w i) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self]
  exact Complex.ofReal_re _

lemma dotProduct_star_self_re_nonneg {m : Type} [Fintype m] (w : m → ℂ) :
    0 ≤ (star w ⬝ᵥ w).re := by
  rw [dotProduct_star_self_re_eq]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (w i)

lemma dotProduct_star_self_re_pos {m : Type} [Fintype m] {w : m → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ w).re := by
  have hex : ∃ i : m, w i ≠ 0 := by
    by_contra hno
    apply hw
    funext i
    by_contra hi
    exact hno ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  rw [dotProduct_star_self_re_eq]
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (w i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩

/-! ## 2. Positive Semidefiniteness, Loewner Partial Order, and Strict Positive Definiteness -/

/-- Standard positive semidefiniteness on `Matrix idx idx ℂ`:
conjugate-transpose Hermitian and nonnegative quadratic form on every complex vector. -/
def IsPSD {idx : Type} [Fintype idx] (A : Matrix idx idx ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v : idx → ℂ, 0 ≤ (star v ⬝ᵥ A.mulVec v).re

/-- Standard Loewner order `A ≼ B` on `Matrix idx idx ℂ`:
`B - A` is conjugate-transpose Hermitian and `0 ≤ (star v ⬝ᵥ ((B - A).mulVec v)).re` for all `v`. -/
def LoewnerLE {idx : Type} [Fintype idx] (A B : Matrix idx idx ℂ) : Prop :=
  (B - A).IsHermitian ∧ ∀ v : idx → ℂ, 0 ≤ (star v ⬝ᵥ (B - A).mulVec v).re

/-- Standard strict positive definiteness on `Matrix idx idx ℂ`:
conjugate-transpose Hermitian and strictly positive quadratic form on every nonzero vector. -/
def IsPosDef {idx : Type} [Fintype idx] (A : Matrix idx idx ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v : idx → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ A.mulVec v).re

lemma loewnerLE_iff_isPSD_sub {idx : Type} [Fintype idx] (A B : Matrix idx idx ℂ) :
    LoewnerLE A B ↔ IsPSD (B - A) := Iff.rfl

lemma LoewnerLE.isPSD_sub {idx : Type} [Fintype idx] {A B : Matrix idx idx ℂ}
    (h : LoewnerLE A B) : IsPSD (B - A) := h

lemma loewnerLE_zero_iff {idx : Type} [Fintype idx] (A : Matrix idx idx ℂ) :
    LoewnerLE 0 A ↔ IsPSD A := by
  simp [LoewnerLE, IsPSD]

lemma IsPosDef.isPSD {idx : Type} [Fintype idx] {A : Matrix idx idx ℂ} (hA : IsPosDef A) :
    IsPSD A := by
  refine ⟨hA.1, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp
  · exact le_of_lt (hA.2 v hv)

lemma isPSD_zero {idx : Type} [Fintype idx] : IsPSD (0 : Matrix idx idx ℂ) := by
  refine ⟨Matrix.isHermitian_zero, fun v => ?_⟩
  simp

lemma isPSD_one {idx : Type} [Fintype idx] [DecidableEq idx] : IsPSD (1 : Matrix idx idx ℂ) := by
  refine ⟨Matrix.isHermitian_one, fun v => ?_⟩
  simpa using dotProduct_star_self_re_nonneg v

lemma isPosDef_one {idx : Type} [Fintype idx] [DecidableEq idx] :
    IsPosDef (1 : Matrix idx idx ℂ) := by
  refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
  simpa using dotProduct_star_self_re_pos hv

lemma IsPSD.add {idx : Type} [Fintype idx] {A B : Matrix idx idx ℂ}
    (hA : IsPSD A) (hB : IsPSD B) : IsPSD (A + B) := by
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (hA.2 v) (hB.2 v)

lemma IsPSD.smul_of_nonneg {idx : Type} [Fintype idx] {A : Matrix idx idx ℂ}
    (hA : IsPSD A) {c : ℝ} (hc : 0 ≤ c) : IsPSD ((c : ℂ) • A) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsHermitian, conjTranspose_smul, hA.1.eq]
  · have hmul : ((c : ℂ) • A).mulVec v = (c : ℂ) • A.mulVec v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hA.2 v)

lemma isPSD_sum {ι idx : Type} [Fintype idx] (s : Finset ι) (f : ι → Matrix idx idx ℂ)
    (hf : ∀ k ∈ s, IsPSD (f k)) : IsPSD (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPSD_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma isPSD_conjTranspose_mul_self {m n : Type} [Fintype m] [Fintype n]
    (K : Matrix m n ℂ) : IsPSD (Kᴴ * K) := by
  refine ⟨by simp [Matrix.IsHermitian], fun v => ?_⟩
  rw [quadForm_conjTranspose_mul_self]
  exact dotProduct_star_self_re_nonneg (K.mulVec v)

lemma isPSD_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n]
    (K : Matrix n m ℂ) : IsPSD (K * Kᴴ) := by
  have h := isPSD_conjTranspose_mul_self (Kᴴ)
  simpa [conjTranspose_conjTranspose] using h

lemma IsPSD.conjTranspose_mul_mul {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} (hA : IsPSD A) (M : Matrix m n ℂ) : IsPSD (Mᴴ * A * M) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsHermitian, conjTranspose_mul, Matrix.mul_assoc, hA.1.eq]
  · rw [quadForm_conjTranspose_mul_mul]
    exact hA.2 (M.mulVec v)

lemma IsPSD.mul_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} (hA : IsPSD A) (K : Matrix n m ℂ) : IsPSD (K * A * Kᴴ) := by
  have h := hA.conjTranspose_mul_mul (Kᴴ)
  simpa [conjTranspose_conjTranspose] using h

lemma IsPosDef.conjTranspose_mul_mul_of_isometry {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℂ} (hA : IsPosDef A) {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) : IsPosDef (Vᴴ * A * V) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp [Matrix.IsHermitian, conjTranspose_mul, Matrix.mul_assoc, hA.1.eq]
  · rw [quadForm_conjTranspose_mul_mul]
    apply hA.2
    intro hVv
    have hv0 : v = 0 := by
      calc v = (1 : Matrix n n ℂ).mulVec v := by simp
        _ = (Vᴴ * V).mulVec v := by rw [hV]
        _ = Vᴴ.mulVec (V.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [hVv]
    exact hv hv0

lemma LoewnerLE.refl {idx : Type} [Fintype idx] (A : Matrix idx idx ℂ) : LoewnerLE A A := by
  change IsPSD (A - A)
  rw [sub_self]
  exact isPSD_zero

lemma LoewnerLE.trans {idx : Type} [Fintype idx] {A B C : Matrix idx idx ℂ}
    (hAB : LoewnerLE A B) (hBC : LoewnerLE B C) : LoewnerLE A C := by
  change IsPSD (C - A)
  have hsum : C - A = (C - B) + (B - A) := by abel
  rw [hsum]
  exact IsPSD.add hBC.isPSD_sub hAB.isPSD_sub

lemma quadForm_im_zero_of_isHermitian {idx : Type} [Fintype idx] {H : Matrix idx idx ℂ}
    (hH : H.IsHermitian) (v : idx → ℂ) :
    (star v ⬝ᵥ H.mulVec v).im = 0 := by
  have hconj : star (star v ⬝ᵥ H.mulVec v) = star v ⬝ᵥ H.mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
    calc ∑ i : idx, v i * ∑ j : idx, star (H i j) * star (v j)
        = ∑ i : idx, ∑ j : idx, v i * H j i * star (v j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hji : star (H i j) = H j i := by
            rw [← conjTranspose_apply, hH.eq]
          rw [hji]
          ring
      _ = ∑ j : idx, ∑ i : idx, star (v j) * (H j i * v i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : idx, star (v j) * ∑ i : idx, H j i * v i := by
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  have him : (star (star v ⬝ᵥ H.mulVec v)).im = -(star v ⬝ᵥ H.mulVec v).im :=
    Complex.conj_im _
  rw [hconj] at him
  linarith

lemma eq_zero_of_isHermitian_quadForm_re_zero {idx : Type} [Fintype idx]
    {H : Matrix idx idx ℂ} (hH : H.IsHermitian)
    (hq : ∀ v : idx → ℂ, (star v ⬝ᵥ H.mulVec v).re = 0) : H = 0 := by
  classical
  have hqC : ∀ v : idx → ℂ, star v ⬝ᵥ H.mulVec v = 0 := fun v => by
    apply Complex.ext
    · simp [hq v]
    · simp [quadForm_im_zero_of_isHermitian hH v]
  have hbilin : ∀ u w : idx → ℂ,
      star (u + w) ⬝ᵥ H.mulVec (u + w) =
        star u ⬝ᵥ H.mulVec u + star w ⬝ᵥ H.mulVec w +
          star u ⬝ᵥ H.mulVec w + star w ⬝ᵥ H.mulVec u := fun u w => by
    rw [Matrix.mulVec_add, star_add, dotProduct_add, add_dotProduct, add_dotProduct]
    ring
  have hbasis : ∀ a b : idx,
      star (fun k => if k = a then (1 : ℂ) else 0) ⬝ᵥ
        H.mulVec (fun k => if k = b then (1 : ℂ) else 0) = H a b := fun a b => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_eq_single a]
    · simp only [ ↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro k _ hka; simp [hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  ext i j
  let ei : idx → ℂ := fun k => if k = i then 1 else 0
  let ej : idx → ℂ := fun k => if k = j then 1 else 0
  have h_diag : ∀ a : idx, H a a = 0 := fun a => by
    rw [← hbasis a a]
    exact hqC _
  by_cases hij : i = j
  · subst hij
    exact h_diag i
  · have h1 := hqC (ei + ej)
    rw [hbilin, hbasis i i, hbasis j j, hbasis i j, hbasis j i, h_diag i, h_diag j] at h1
    have h2 := hqC (ei + Complex.I • ej)
    have hsmulR : star ei ⬝ᵥ H.mulVec (Complex.I • ej) = Complex.I * H i j := by
      have hm : H.mulVec (Complex.I • ej) = Complex.I • H.mulVec ej := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hm, dotProduct_smul, smul_eq_mul, hbasis i j]
    have hsmulL : star (Complex.I • ej) ⬝ᵥ H.mulVec ei = -Complex.I * H j i := by
      have hs : star (Complex.I • ej) = (-Complex.I) • star ej := by
        ext r; simp [Pi.star_apply]
      rw [hs, smul_dotProduct, smul_eq_mul, hbasis j i]
    have hsmulBoth : star (Complex.I • ej) ⬝ᵥ H.mulVec (Complex.I • ej) = H j j := by
      have hm : H.mulVec (Complex.I • ej) = Complex.I • H.mulVec ej := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have hs : star (Complex.I • ej) = (-Complex.I) • star ej := by
        ext r; simp [Pi.star_apply]
      rw [hm, hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hbasis j j]
      ring_nf
      simp [Complex.I_sq]
    rw [hbilin, hbasis i i, hsmulBoth, hsmulR, hsmulL, h_diag i, h_diag j] at h2
    have hsum0 : H i j + H j i = 0 := by linear_combination h1
    have hdiff0 : H i j - H j i = 0 := by
      have hI : Complex.I * (H i j - H j i) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    have h2ij : (2 : ℂ) * H i j = 0 := by linear_combination hsum0 + hdiff0
    simpa using (mul_eq_zero.mp h2ij).resolve_left (by norm_num)

lemma LoewnerLE.antisymm {idx : Type} [Fintype idx] {A B : Matrix idx idx ℂ}
    (hAB : LoewnerLE A B) (hBA : LoewnerLE B A) : A = B := by
  have hzero : B - A = 0 := by
    apply eq_zero_of_isHermitian_quadForm_re_zero hAB.1
    intro v
    have h1 := hAB.2 v
    have h2 := hBA.2 v
    have hneg : (star v ⬝ᵥ (A - B).mulVec v).re = -(star v ⬝ᵥ (B - A).mulVec v).re := by
      have hsub : A - B = -(B - A) := by abel
      rw [hsub, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
    linarith
  exact (sub_eq_zero.mp hzero).symm

lemma LoewnerLE.add {idx : Type} [Fintype idx] {A₁ B₁ A₂ B₂ : Matrix idx idx ℂ}
    (h1 : LoewnerLE A₁ B₁) (h2 : LoewnerLE A₂ B₂) :
    LoewnerLE (A₁ + A₂) (B₁ + B₂) := by
  change IsPSD ((B₁ + B₂) - (A₁ + A₂))
  have hsub : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [hsub]
  exact IsPSD.add h1.isPSD_sub h2.isPSD_sub

lemma LoewnerLE.smul_of_nonneg {idx : Type} [Fintype idx] {A B : Matrix idx idx ℂ}
    (hAB : LoewnerLE A B) {c : ℝ} (hc : 0 ≤ c) :
    LoewnerLE ((c : ℂ) • A) ((c : ℂ) • B) := by
  change IsPSD ((c : ℂ) • B - (c : ℂ) • A)
  have hsub : (c : ℂ) • B - (c : ℂ) • A = (c : ℂ) • (B - A) := by rw [← smul_sub]
  rw [hsub]
  exact IsPSD.smul_of_nonneg hAB.isPSD_sub hc

lemma LoewnerLE.mul_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n]
    {A B : Matrix m m ℂ} (hAB : LoewnerLE A B) (K : Matrix n m ℂ) :
    LoewnerLE (K * A * Kᴴ) (K * B * Kᴴ) := by
  change IsPSD (K * B * Kᴴ - K * A * Kᴴ)
  have hsub : K * B * Kᴴ - K * A * Kᴴ = K * (B - A) * Kᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub]
  exact IsPSD.mul_mul_conjTranspose hAB.isPSD_sub K

lemma LoewnerLE.conjTranspose_mul_mul {m n : Type} [Fintype m] [Fintype n]
    {A B : Matrix m m ℂ} (hAB : LoewnerLE A B) (M : Matrix m n ℂ) :
    LoewnerLE (Mᴴ * A * M) (Mᴴ * B * M) := by
  change IsPSD (Mᴴ * B * M - Mᴴ * A * M)
  have hsub : Mᴴ * B * M - Mᴴ * A * M = Mᴴ * (B - A) * M := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub]
  exact IsPSD.conjTranspose_mul_mul hAB.isPSD_sub M

/-- Any Hermitian idempotent projection `P` satisfies `IsPSD P` and `LoewnerLE P 1`. -/
lemma isPSD_and_le_one_of_proj {idx : Type} [Fintype idx] [DecidableEq idx]
    {P : Matrix idx idx ℂ} (hH : P.IsHermitian) (hIdem : P * P = P) :
    IsPSD P ∧ LoewnerLE P 1 := by
  have hP : IsPSD P := by
    have hEq : Pᴴ * P = P := by rw [hH.eq, hIdem]
    rw [← hEq]
    exact isPSD_conjTranspose_mul_self P
  have h1P : IsPSD (1 - P) := by
    have hEq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hH.eq]
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hIdem]; abel
    rw [← hEq]
    exact isPSD_conjTranspose_mul_self (1 - P)
  exact ⟨hP, h1P⟩

/-- Weighted sum of PSD projections with total sum bounded by `1` obeys `0 ≼ ∑ c_b P_b ≼ η • 1`. -/
lemma loewner_subunital_of_projections {β idx : Type} [Fintype β] [Fintype idx] [DecidableEq idx]
    (P : β → Matrix idx idx ℂ) (c : β → ℝ) (η : ℝ)
    (hP_psd : ∀ b, IsPSD (P b))
    (hP_sum : LoewnerLE (∑ b : β, P b) 1)
    (hc_nonneg : ∀ b, 0 ≤ c b)
    (hc_le : ∀ b, c b ≤ η)
    (hη : 0 ≤ η) :
    LoewnerLE 0 (∑ b : β, (c b : ℂ) • P b) ∧
      LoewnerLE (∑ b : β, (c b : ℂ) • P b) ((η : ℂ) • (1 : Matrix idx idx ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [loewnerLE_zero_iff]
    exact isPSD_sum Finset.univ (fun b => (c b : ℂ) • P b) fun b _ =>
      (hP_psd b).smul_of_nonneg (hc_nonneg b)
  · change IsPSD ((η : ℂ) • (1 : Matrix idx idx ℂ) - ∑ b : β, (c b : ℂ) • P b)
    have hdecomp : (η : ℂ) • (1 : Matrix idx idx ℂ) - ∑ b : β, (c b : ℂ) • P b =
        (η : ℂ) • ((1 : Matrix idx idx ℂ) - ∑ b : β, P b) +
          ∑ b : β, ((η - c b : ℝ) : ℂ) • P b := by
      rw [smul_sub, Finset.smul_sum]
      have hdiff : ∀ b : β, ((η - c b : ℝ) : ℂ) • P b = (η : ℂ) • P b - (c b : ℂ) • P b := by
        intro b
        push_cast
        rw [sub_smul]
      simp_rw [hdiff, Finset.sum_sub_distrib]
      abel
    rw [hdecomp]
    refine IsPSD.add (IsPSD.smul_of_nonneg hP_sum.isPSD_sub hη) ?_
    exact isPSD_sum Finset.univ (fun b => ((η - c b : ℝ) : ℂ) • P b) fun b _ =>
      (hP_psd b).smul_of_nonneg (sub_nonneg.mpr (hc_le b))

/-! ## 3. Spectral Positive Semidefinite Square Root `psdSqrt` -/

lemma eigenvalues_nonneg_of_isPSD {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPSD A) (i : idx) :
    0 ≤ hA.1.eigenvalues i := by
  rw [hA.1.eigenvalues_eq i]
  exact hA.2 _

lemma eigenvalues_pos_of_isPosDef {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPosDef A) (i : idx) :
    0 < hA.1.eigenvalues i := by
  rw [hA.1.eigenvalues_eq i]
  apply hA.2
  intro hzero
  let U : Matrix idx idx ℂ := hA.1.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (SetLike.coe_mem hA.1.eigenvectorUnitary).1
  have hdiag : (Uᴴ * U) i i = 1 := by simp [hU_left]
  have hzero_diag : (Uᴴ * U) i i = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : U j i = 0 := by
      have hfun := congr_fun hzero j
      simpa [U, Matrix.IsHermitian.eigenvectorUnitary_apply] using hfun
    simp [conjTranspose_apply, hj]
  rw [hzero_diag] at hdiag
  exact zero_ne_one hdiag

/-- Hermitian positive semidefinite square root constructed via the finite-dimensional
spectral theorem `Matrix.IsHermitian.spectral_theorem`. -/
def psdSqrt {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPSD A) : Matrix idx idx ℂ :=
  let U : Matrix idx idx ℂ := hA.1.eigenvectorUnitary
  U * Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ)) * Uᴴ

lemma psdSqrt_isHermitian {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPSD A) : (psdSqrt hA).IsHermitian := by
  dsimp [psdSqrt, Matrix.IsHermitian]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hdiag : (Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [hdiag, Matrix.mul_assoc]

lemma psdSqrt_mul_self {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPSD A) : psdSqrt hA * psdSqrt hA = A := by
  dsimp [psdSqrt]
  let U : Matrix idx idx ℂ := hA.1.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (SetLike.coe_mem hA.1.eigenvectorUnitary).1
  let D : Matrix idx idx ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ))
  have hmid : (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * D) * Uᴴ := by
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by noncomm_ring
      _ = U * D * 1 * D * Uᴴ := by rw [hU_left]
      _ = U * (D * D) * Uᴴ := by noncomm_ring
  rw [hmid]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.diagonal (funext fun i => ?_)
    have hnn := eigenvalues_nonneg_of_isPSD hA i
    simp [Function.comp, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  rw [hDD]
  have hspec := hA.1.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc] using hspec.symm

lemma psdSqrt_isPSD {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPSD A) : IsPSD (psdSqrt hA) := by
  dsimp [psdSqrt]
  let U : Matrix idx idx ℂ := hA.1.eigenvectorUnitary
  let D4 : Matrix idx idx ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (Real.sqrt (hA.1.eigenvalues i)) : ℂ))
  have hD4_H : D4ᴴ = D4 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D4]
    · simp [D4, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hEq : (D4 * Uᴴ)ᴴ * (D4 * Uᴴ) =
      U * Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ)) * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hD4_H]
    have hD4sq : D4 * D4 =
        Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ)) := by
      dsimp [D4]
      rw [Matrix.diagonal_mul_diagonal]
      refine congr_arg Matrix.diagonal (funext fun i => ?_)
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    calc U * D4 * (D4 * Uᴴ) = U * (D4 * D4) * Uᴴ := by noncomm_ring
      _ = U * Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ)) * Uᴴ := by
        rw [hD4sq]
  rw [← hEq]
  exact isPSD_conjTranspose_mul_self (D4 * Uᴴ)

/-- Inverse square root of a strictly positive-definite matrix, satisfying
`posDefInvSqrt hA * psdSqrt hA.isPSD = 1`. -/
def posDefInvSqrt {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPosDef A) : Matrix idx idx ℂ :=
  let U : Matrix idx idx ℂ := hA.1.eigenvectorUnitary
  U * Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ)) * Uᴴ

lemma posDefInvSqrt_mul_psdSqrt {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : IsPosDef A) :
    posDefInvSqrt hA * psdSqrt hA.isPSD = 1 := by
  dsimp [posDefInvSqrt, psdSqrt, IsPosDef.isPSD]
  let U : Matrix idx idx ℂ := hA.1.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (SetLike.coe_mem hA.1.eigenvectorUnitary).1
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (SetLike.coe_mem hA.1.eigenvectorUnitary).2
  let Dinv : Matrix idx idx ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ))
  let D : Matrix idx idx ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ))
  have hDD : Dinv * D = 1 := by
    dsimp [Dinv, D]
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ) *
        (Real.sqrt (hA.1.eigenvalues i) : ℂ)) = fun _ => (1 : ℂ) := by
      funext i
      have hpos : 0 < Real.sqrt (hA.1.eigenvalues i) :=
        Real.sqrt_pos.mpr (eigenvalues_pos_of_isPosDef hA i)
      have hne : (Real.sqrt (hA.1.eigenvalues i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      exact inv_mul_cancel₀ hne
    rw [hfun, Matrix.diagonal_one]
  calc (U * Dinv * Uᴴ) * (U * D * Uᴴ)
      = U * Dinv * (Uᴴ * U) * D * Uᴴ := by noncomm_ring
    _ = U * (Dinv * D) * Uᴴ := by rw [hU_left]; noncomm_ring
    _ = U * Uᴴ := by rw [hDD]; noncomm_ring
    _ = 1 := hU_right

/-! ## 4. Matrix Tensor Products (`⊗ₘ`) and Right Partial Trace -/

/-- Matrix Kronecker tensor product on product index types. -/
def tensorProd {m₁ m₂ n₁ n₂ : Type}
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) : Matrix (m₁ × n₁) (m₂ × n₂) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

scoped infixl:70 " ⊗ₘ " => tensorProd

@[simp]
lemma tensorProd_apply {m₁ m₂ n₁ n₂ : Type}
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) (p : m₁ × n₁) (q : m₂ × n₂) :
    (A ⊗ₘ B) p q = A p.1 q.1 * B p.2 q.2 := rfl

lemma tensorProd_mul {m₁ m₂ m₃ n₁ n₂ n₃ : Type} [Fintype m₂] [Fintype n₂]
    (A₁ : Matrix m₁ m₂ ℂ) (B₁ : Matrix n₁ n₂ ℂ)
    (A₂ : Matrix m₂ m₃ ℂ) (B₂ : Matrix n₂ n₃ ℂ) :
    (A₁ ⊗ₘ B₁) * (A₂ ⊗ₘ B₂) = (A₁ * A₂) ⊗ₘ (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₃, j₃⟩
  simp only [Matrix.mul_apply, tensorProd_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  ring

lemma tensorProd_conjTranspose {m₁ m₂ n₁ n₂ : Type}
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    (A ⊗ₘ B)ᴴ = Aᴴ ⊗ₘ Bᴴ := by
  ext ⟨i₂, j₂⟩ ⟨i₁, j₁⟩
  simp [tensorProd_apply, conjTranspose_apply]

lemma tensorProd_one {m n : Type} [DecidableEq m] [DecidableEq n] :
    (1 : Matrix m m ℂ) ⊗ₘ (1 : Matrix n n ℂ) = (1 : Matrix (m × n) (m × n) ℂ) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [tensorProd_apply, Matrix.one_apply, Prod.ext_iff, hi, hj]

lemma tensorProd_add_left {m₁ m₂ n₁ n₂ : Type}
    (A₁ A₂ : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    (A₁ + A₂) ⊗ₘ B = A₁ ⊗ₘ B + A₂ ⊗ₘ B := by
  ext p q; simp [tensorProd_apply, add_mul]

lemma tensorProd_add_right {m₁ m₂ n₁ n₂ : Type}
    (A : Matrix m₁ m₂ ℂ) (B₁ B₂ : Matrix n₁ n₂ ℂ) :
    A ⊗ₘ (B₁ + B₂) = A ⊗ₘ B₁ + A ⊗ₘ B₂ := by
  ext p q; simp [tensorProd_apply, mul_add]

lemma tensorProd_sub_left {m₁ m₂ n₁ n₂ : Type}
    (A₁ A₂ : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    (A₁ - A₂) ⊗ₘ B = A₁ ⊗ₘ B - A₂ ⊗ₘ B := by
  ext p q; simp [tensorProd_apply, sub_mul]

lemma tensorProd_sub_right {m₁ m₂ n₁ n₂ : Type}
    (A : Matrix m₁ m₂ ℂ) (B₁ B₂ : Matrix n₁ n₂ ℂ) :
    A ⊗ₘ (B₁ - B₂) = A ⊗ₘ B₁ - A ⊗ₘ B₂ := by
  ext p q; simp [tensorProd_apply, mul_sub]

lemma tensorProd_smul_left {m₁ m₂ n₁ n₂ : Type}
    (c : ℂ) (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    (c • A) ⊗ₘ B = c • (A ⊗ₘ B) := by
  ext p q; simp [tensorProd_apply, mul_assoc]

lemma tensorProd_smul_right {m₁ m₂ n₁ n₂ : Type}
    (c : ℂ) (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    A ⊗ₘ (c • B) = c • (A ⊗ₘ B) := by
  ext p q; simp [tensorProd_apply]; ring

@[simp]
lemma tensorProd_zero_left {m₁ m₂ n₁ n₂ : Type} (B : Matrix n₁ n₂ ℂ) :
    (0 : Matrix m₁ m₂ ℂ) ⊗ₘ B = 0 := by
  ext p q; simp [tensorProd_apply]

@[simp]
lemma tensorProd_zero_right {m₁ m₂ n₁ n₂ : Type} (A : Matrix m₁ m₂ ℂ) :
    A ⊗ₘ (0 : Matrix n₁ n₂ ℂ) = 0 := by
  ext p q; simp [tensorProd_apply]

lemma trace_tensorProd {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₘ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, tensorProd_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

lemma isHermitian_tensorProd {m n : Type} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₘ B).IsHermitian := by
  dsimp [Matrix.IsHermitian]
  rw [tensorProd_conjTranspose, hA.eq, hB.eq]

lemma quadForm_one_tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix n n ℂ) (v : m × n → ℂ) :
    star v ⬝ᵥ ((1 : Matrix m m ℂ) ⊗ₘ M).mulVec v =
      ∑ i : m, star (fun b => v (i, b)) ⬝ᵥ M.mulVec (fun b => v (i, b)) := by
  simp only [dotProduct, Matrix.mulVec, tensorProd_apply, Fintype.sum_prod_type,
    Pi.star_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hxi
    have hix : i ≠ x := Ne.symm hxi
    simp [hix]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma IsPSD.one_tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    {M : Matrix n n ℂ} (hM : IsPSD M) : IsPSD ((1 : Matrix m m ℂ) ⊗ₘ M) := by
  refine ⟨isHermitian_tensorProd Matrix.isHermitian_one hM.1, fun v => ?_⟩
  rw [quadForm_one_tensorProd, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hM.2 (fun b => v (i, b))

lemma IsPosDef.one_tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : IsPosDef ((1 : Matrix m m ℂ) ⊗ₘ M) := by
  refine ⟨isHermitian_tensorProd Matrix.isHermitian_one hM.1, fun v hv => ?_⟩
  have hex : ∃ i₀ : m, (fun b => v (i₀, b)) ≠ 0 := by
    by_contra hno
    apply hv
    funext ⟨i, b⟩
    by_contra hib
    exact hno ⟨i, fun hfun => hib (congr_fun hfun b)⟩
  rcases hex with ⟨i₀, hi₀⟩
  rw [quadForm_one_tensorProd, Complex.re_sum]
  exact Finset.sum_pos' (fun i _ => hM.isPSD.2 (fun b => v (i, b)))
    ⟨i₀, Finset.mem_univ i₀, hM.2 _ hi₀⟩

lemma LoewnerLE.one_tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    {M₁ M₂ : Matrix n n ℂ} (hM : LoewnerLE M₁ M₂) :
    LoewnerLE ((1 : Matrix m m ℂ) ⊗ₘ M₁) ((1 : Matrix m m ℂ) ⊗ₘ M₂) := by
  change IsPSD ((1 : Matrix m m ℂ) ⊗ₘ M₂ - (1 : Matrix m m ℂ) ⊗ₘ M₁)
  rw [← tensorProd_sub_right]
  exact IsPSD.one_tensorProd (m := m) hM.isPSD_sub

lemma IsPSD.tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊗ₘ B) := by
  let S := psdSqrt hA
  have hSH : Sᴴ = S := psdSqrt_isHermitian hA
  have hSS : S * S = A := psdSqrt_mul_self hA
  have hfact : (S ⊗ₘ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₘ B) *
      (S ⊗ₘ (1 : Matrix n n ℂ))ᴴ = A ⊗ₘ B := by
    rw [tensorProd_conjTranspose, hSH, conjTranspose_one, tensorProd_mul, tensorProd_mul]
    simp [hSS]
  rw [← hfact]
  exact (hB.one_tensorProd (m := m)).mul_mul_conjTranspose (S ⊗ₘ (1 : Matrix n n ℂ))

lemma IsPosDef.tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : IsPosDef A) (hB : IsPosDef B) :
    IsPosDef (A ⊗ₘ B) := by
  let S := psdSqrt hA.isPSD
  let Sinv := posDefInvSqrt hA
  have hSH : Sᴴ = S := psdSqrt_isHermitian hA.isPSD
  have hSS : S * S = A := psdSqrt_mul_self hA.isPSD
  have hSinvS : Sinv * S = 1 := posDefInvSqrt_mul_psdSqrt hA
  have hfact : A ⊗ₘ B = (S ⊗ₘ (1 : Matrix n n ℂ))ᴴ * ((1 : Matrix m m ℂ) ⊗ₘ B) *
      (S ⊗ₘ (1 : Matrix n n ℂ)) := by
    rw [tensorProd_conjTranspose, hSH, conjTranspose_one, tensorProd_mul, tensorProd_mul]
    simp [hSS]
  refine ⟨isHermitian_tensorProd hA.1 hB.1, fun v hv => ?_⟩
  rw [hfact, quadForm_conjTranspose_mul_mul]
  apply (hB.one_tensorProd (m := m)).2
  intro hSv
  apply hv
  have hleft : (Sinv ⊗ₘ (1 : Matrix n n ℂ)) * (S ⊗ₘ (1 : Matrix n n ℂ)) = 1 := by
    rw [tensorProd_mul, hSinvS, Matrix.mul_one, tensorProd_one]
  calc v = (1 : Matrix (m × n) (m × n) ℂ).mulVec v := by simp
    _ = ((Sinv ⊗ₘ (1 : Matrix n n ℂ)) * (S ⊗ₘ (1 : Matrix n n ℂ))).mulVec v := by rw [hleft]
    _ = (Sinv ⊗ₘ (1 : Matrix n n ℂ)).mulVec ((S ⊗ₘ (1 : Matrix n n ℂ)).mulVec v) := by
      rw [Matrix.mulVec_mulVec]
    _ = 0 := by simp [hSv]

/-- Partial trace over the second (right) tensor factor:
`(Tr_2 Z)_{i, j} = ∑_{b : n} Z_{(i, b), (j, b)}`. -/
def partialTraceRight {m n : Type} [Fintype n]
    (Z : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ b : n, Z (i, b) (j, b)

@[simp]
lemma partialTraceRight_apply {m n : Type} [Fintype n]
    (Z : Matrix (m × n) (m × n) ℂ) (i j : m) :
    partialTraceRight Z i j = ∑ b : n, Z (i, b) (j, b) := rfl

lemma partialTraceRight_add {m n : Type} [Fintype n]
    (Z₁ Z₂ : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (Z₁ + Z₂) = partialTraceRight Z₁ + partialTraceRight Z₂ := by
  ext i j; simp [partialTraceRight_apply, Finset.sum_add_distrib]

lemma partialTraceRight_sub {m n : Type} [Fintype n]
    (Z₁ Z₂ : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (Z₁ - Z₂) = partialTraceRight Z₁ - partialTraceRight Z₂ := by
  ext i j; simp [partialTraceRight_apply, Finset.sum_sub_distrib]

lemma partialTraceRight_smul {m n : Type} [Fintype n]
    (c : ℂ) (Z : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (c • Z) = c • partialTraceRight Z := by
  ext i j; simp [partialTraceRight_apply, Finset.mul_sum]

@[simp]
lemma partialTraceRight_zero {m n : Type} [Fintype n] :
    partialTraceRight (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext i j; simp [partialTraceRight_apply]

lemma trace_partialTraceRight {m n : Type} [Fintype m] [Fintype n]
    (Z : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRight Z).trace = Z.trace := by
  simp [Matrix.trace, Matrix.diag, partialTraceRight_apply, Fintype.sum_prod_type]

lemma partialTraceRight_tensorProd {m n : Type} [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRight (A ⊗ₘ B) = B.trace • A := by
  ext i j
  simp only [partialTraceRight_apply, tensorProd_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, ← Finset.mul_sum]
  ring

lemma partialTraceRight_weighted_tensorProd {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix n n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRight (((1 : Matrix m m ℂ) ⊗ₘ M) * (A ⊗ₘ B)) = (B * M).trace • A := by
  rw [tensorProd_mul, Matrix.one_mul, partialTraceRight_tensorProd, Matrix.trace_mul_comm]

/-! ## 5. Finite-Kraus Completely Positive Maps and Trace Preservation -/

/-- A genuine finite-Kraus completely positive map `Φ : M_{d_in}(ℂ) → M_{d_out}(ℂ)`,
given by a finite family of Kraus matrices `K_k : Matrix d_out d_in ℂ`. -/
structure KrausCPMap (d_in d_out : Type) [Fintype d_in] [Fintype d_out] where
  /-- Finite Kraus index type. -/
  ι : Type
  /-- Finiteness instance for the Kraus index type. -/
  instFintype : Fintype ι
  /-- Kraus operator family `K_k`. -/
  kraus : ι → Matrix d_out d_in ℂ

attribute [instance] KrausCPMap.instFintype

namespace KrausCPMap

section General

variable {d_in d_out d_mid : Type} [Fintype d_in] [Fintype d_out] [Fintype d_mid]

/-- Forward (Schrödinger-picture) action `Φ(A) = ∑_k K_k A K_kᴴ`. -/
def apply (Φ : KrausCPMap d_in d_out) (A : Matrix d_in d_in ℂ) : Matrix d_out d_out ℂ :=
  ∑ k : Φ.ι, Φ.kraus k * A * (Φ.kraus k)ᴴ

/-- Adjoint (Heisenberg-picture) action `Φ*(E) = ∑_k K_kᴴ E K_k`. -/
def dual (Φ : KrausCPMap d_in d_out) (E : Matrix d_out d_out ℂ) : Matrix d_in d_in ℂ :=
  ∑ k : Φ.ι, (Φ.kraus k)ᴴ * E * Φ.kraus k

@[simp]
lemma apply_zero (Φ : KrausCPMap d_in d_out) : Φ.apply 0 = 0 := by
  simp [apply]

lemma apply_add (Φ : KrausCPMap d_in d_out) (A B : Matrix d_in d_in ℂ) :
    Φ.apply (A + B) = Φ.apply A + Φ.apply B := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma apply_sub (Φ : KrausCPMap d_in d_out) (A B : Matrix d_in d_in ℂ) :
    Φ.apply (A - B) = Φ.apply A - Φ.apply B := by
  simp only [apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma apply_smul (Φ : KrausCPMap d_in d_out) (c : ℂ) (A : Matrix d_in d_in ℂ) :
    Φ.apply (c • A) = c • Φ.apply A := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Packaging of a `KrausCPMap` as a genuine `ℂ`-linear map between matrix algebras. -/
def toLinearMap (Φ : KrausCPMap d_in d_out) :
    Matrix d_in d_in ℂ →ₗ[ℂ] Matrix d_out d_out ℂ where
  toFun := Φ.apply
  map_add' := Φ.apply_add
  map_smul' := Φ.apply_smul

@[simp]
lemma toLinearMap_apply (Φ : KrausCPMap d_in d_out) (A : Matrix d_in d_in ℂ) :
    Φ.toLinearMap A = Φ.apply A := rfl

@[simp]
lemma dual_zero (Φ : KrausCPMap d_in d_out) : Φ.dual 0 = 0 := by
  simp [dual]

lemma dual_add (Φ : KrausCPMap d_in d_out) (E₁ E₂ : Matrix d_out d_out ℂ) :
    Φ.dual (E₁ + E₂) = Φ.dual E₁ + Φ.dual E₂ := by
  simp only [dual, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma dual_sub (Φ : KrausCPMap d_in d_out) (E₁ E₂ : Matrix d_out d_out ℂ) :
    Φ.dual (E₁ - E₂) = Φ.dual E₁ - Φ.dual E₂ := by
  simp only [dual, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma dual_smul (Φ : KrausCPMap d_in d_out) (c : ℂ) (E : Matrix d_out d_out ℂ) :
    Φ.dual (c • E) = c • Φ.dual E := by
  simp only [dual, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Exact Hilbert–Schmidt trace duality: `Tr(E Φ(A)) = Tr(Φ*(E) A)`. -/
lemma trace_mul_apply (Φ : KrausCPMap d_in d_out)
    (E : Matrix d_out d_out ℂ) (A : Matrix d_in d_in ℂ) :
    (E * Φ.apply A).trace = (Φ.dual E * A).trace := by
  simp only [apply, dual, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc (E * (Φ.kraus k * A * (Φ.kraus k)ᴴ)).trace
      = ((E * Φ.kraus k * A) * (Φ.kraus k)ᴴ).trace := by simp [Matrix.mul_assoc]
    _ = ((Φ.kraus k)ᴴ * (E * Φ.kraus k * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((Φ.kraus k)ᴴ * E * Φ.kraus k * A).trace := by simp [Matrix.mul_assoc]

lemma trace_apply [DecidableEq d_out] (Φ : KrausCPMap d_in d_out) (A : Matrix d_in d_in ℂ) :
    (Φ.apply A).trace = (Φ.dual 1 * A).trace := by
  simpa using Φ.trace_mul_apply 1 A

lemma apply_isPSD (Φ : KrausCPMap d_in d_out) {A : Matrix d_in d_in ℂ} (hA : IsPSD A) :
    IsPSD (Φ.apply A) :=
  isPSD_sum Finset.univ (fun k => Φ.kraus k * A * (Φ.kraus k)ᴴ) fun k _ =>
    hA.mul_mul_conjTranspose (Φ.kraus k)

lemma dual_isPSD (Φ : KrausCPMap d_in d_out) {E : Matrix d_out d_out ℂ} (hE : IsPSD E) :
    IsPSD (Φ.dual E) :=
  isPSD_sum Finset.univ (fun k => (Φ.kraus k)ᴴ * E * Φ.kraus k) fun k _ =>
    hE.conjTranspose_mul_mul (Φ.kraus k)

lemma dual_one_isPSD [DecidableEq d_out] (Φ : KrausCPMap d_in d_out) :
    IsPSD (Φ.dual 1) :=
  Φ.dual_isPSD isPSD_one

lemma apply_mono (Φ : KrausCPMap d_in d_out) {A B : Matrix d_in d_in ℂ}
    (hAB : LoewnerLE A B) : LoewnerLE (Φ.apply A) (Φ.apply B) := by
  rw [loewnerLE_iff_isPSD_sub, ← Φ.apply_sub]
  exact Φ.apply_isPSD hAB.isPSD_sub

lemma dual_mono (Φ : KrausCPMap d_in d_out) {E₁ E₂ : Matrix d_out d_out ℂ}
    (hE : LoewnerLE E₁ E₂) : LoewnerLE (Φ.dual E₁) (Φ.dual E₂) := by
  rw [loewnerLE_iff_isPSD_sub, ← Φ.dual_sub]
  exact Φ.dual_isPSD hE.isPSD_sub

/-- Ancilla amplification `Φ ⊗ id_env` witnessing genuine complete positivity on arbitrary
finite-dimensional composite systems. -/
def amplify (Φ : KrausCPMap d_in d_out) (env : Type) [Fintype env] [DecidableEq env] :
    KrausCPMap (d_in × env) (d_out × env) where
  ι := Φ.ι
  instFintype := Φ.instFintype
  kraus k := Φ.kraus k ⊗ₘ (1 : Matrix env env ℂ)

lemma amplify_apply_tensorProd (Φ : KrausCPMap d_in d_out) (env : Type)
    [Fintype env] [DecidableEq env] (A : Matrix d_in d_in ℂ) (B : Matrix env env ℂ) :
    (Φ.amplify env).apply (A ⊗ₘ B) = Φ.apply A ⊗ₘ B := by
  change (∑ k : Φ.ι, (Φ.kraus k ⊗ₘ (1 : Matrix env env ℂ)) * (A ⊗ₘ B) *
      (Φ.kraus k ⊗ₘ (1 : Matrix env env ℂ))ᴴ) = Φ.apply A ⊗ₘ B
  have hterm : ∀ k : Φ.ι,
      (Φ.kraus k ⊗ₘ (1 : Matrix env env ℂ)) * (A ⊗ₘ B) *
        (Φ.kraus k ⊗ₘ (1 : Matrix env env ℂ))ᴴ =
        (Φ.kraus k * A * (Φ.kraus k)ᴴ) ⊗ₘ B := fun k => by
    rw [tensorProd_conjTranspose, conjTranspose_one, tensorProd_mul, tensorProd_mul]
    simp
  simp_rw [hterm]
  ext p q
  simp [apply, Matrix.sum_apply, tensorProd_apply, Finset.sum_mul]

/-- Genuine complete positivity: for every finite-dimensional environment `env`,
`Φ ⊗ id_env` preserves positive semidefiniteness on the joint tensor-product space. -/
theorem isCompletelyPositive (Φ : KrausCPMap d_in d_out) (env : Type)
    [Fintype env] [DecidableEq env] {Z : Matrix (d_in × env) (d_in × env) ℂ}
    (hZ : IsPSD Z) : IsPSD ((Φ.amplify env).apply Z) :=
  (Φ.amplify env).apply_isPSD hZ

/-- Standard trace-preservation property `∀ A, Tr(Φ(A)) = Tr(A)`. -/
def IsTracePreserving (Φ : KrausCPMap d_in d_out) : Prop :=
  ∀ A : Matrix d_in d_in ℂ, (Φ.apply A).trace = A.trace

/-- Exact characterization of trace preservation via the dual identity condition `Φ*(I) = I`. -/
theorem isTracePreserving_iff_dual_one [DecidableEq d_in] [DecidableEq d_out]
    (Φ : KrausCPMap d_in d_out) :
    Φ.IsTracePreserving ↔ Φ.dual 1 = 1 := by
  constructor
  · intro hTP
    ext i j
    have h := hTP (matUnit j i)
    rw [Φ.trace_apply, trace_mul_matUnit] at h
    have hR : (matUnit j i).trace = (1 : Matrix d_in d_in ℂ) i j := by
      have h1 := trace_mul_matUnit (1 : Matrix d_in d_in ℂ) j i
      simpa using h1
    rw [hR] at h
    exact h
  · intro hdual A
    rw [Φ.trace_apply, hdual, Matrix.one_mul]

/-- Composition `Ψ ∘ Φ` of two finite-Kraus CP maps. -/
def comp (Ψ : KrausCPMap d_mid d_out) (Φ : KrausCPMap d_in d_mid) :
    KrausCPMap d_in d_out where
  ι := Ψ.ι × Φ.ι
  instFintype := inferInstance
  kraus p := Ψ.kraus p.1 * Φ.kraus p.2

lemma comp_apply (Ψ : KrausCPMap d_mid d_out) (Φ : KrausCPMap d_in d_mid)
    (A : Matrix d_in d_in ℂ) :
    (Ψ.comp Φ).apply A = Ψ.apply (Φ.apply A) := by
  change (∑ p : Ψ.ι × Φ.ι, (Ψ.kraus p.1 * Φ.kraus p.2) * A *
      (Ψ.kraus p.1 * Φ.kraus p.2)ᴴ) =
    ∑ k₁ : Ψ.ι, Ψ.kraus k₁ * (∑ k₂ : Φ.ι, Φ.kraus k₂ * A * (Φ.kraus k₂)ᴴ) * (Ψ.kraus k₁)ᴴ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

lemma comp_dual (Ψ : KrausCPMap d_mid d_out) (Φ : KrausCPMap d_in d_mid)
    (E : Matrix d_out d_out ℂ) :
    (Ψ.comp Φ).dual E = Φ.dual (Ψ.dual E) := by
  change (∑ p : Ψ.ι × Φ.ι, (Ψ.kraus p.1 * Φ.kraus p.2)ᴴ * E *
      (Ψ.kraus p.1 * Φ.kraus p.2)) =
    ∑ k₂ : Φ.ι, (Φ.kraus k₂)ᴴ * (∑ k₁ : Ψ.ι, (Ψ.kraus k₁)ᴴ * E * Ψ.kraus k₁) * Φ.kraus k₂
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Finite sum `∑_{k : K} Φ_k` of finite-Kraus CP maps over the same input/output spaces. -/
def sum {K : Type} [Fintype K] (Φ : K → KrausCPMap d_in d_out) :
    KrausCPMap d_in d_out where
  ι := Σ k : K, (Φ k).ι
  instFintype := inferInstance
  kraus p := (Φ p.1).kraus p.2

lemma sum_apply {K : Type} [Fintype K] (Φ : K → KrausCPMap d_in d_out)
    (A : Matrix d_in d_in ℂ) :
    (sum Φ).apply A = ∑ k : K, (Φ k).apply A := by
  change (∑ p : (Σ k : K, (Φ k).ι), (Φ p.1).kraus p.2 * A * ((Φ p.1).kraus p.2)ᴴ) =
    ∑ k : K, ∑ r : (Φ k).ι, (Φ k).kraus r * A * ((Φ k).kraus r)ᴴ
  exact Fintype.sum_sigma _

lemma sum_dual {K : Type} [Fintype K] (Φ : K → KrausCPMap d_in d_out)
    (E : Matrix d_out d_out ℂ) :
    (sum Φ).dual E = ∑ k : K, (Φ k).dual E := by
  change (∑ p : (Σ k : K, (Φ k).ι), ((Φ p.1).kraus p.2)ᴴ * E * (Φ p.1).kraus p.2) =
    ∑ k : K, ∑ r : (Φ k).ι, ((Φ k).kraus r)ᴴ * E * (Φ k).kraus r
  exact Fintype.sum_sigma _

/-- Binary sum `Φ₁ + Φ₂` of two finite-Kraus CP maps. -/
def add (Φ₁ Φ₂ : KrausCPMap d_in d_out) : KrausCPMap d_in d_out where
  ι := Φ₁.ι ⊕ Φ₂.ι
  instFintype := inferInstance
  kraus
    | Sum.inl i => Φ₁.kraus i
    | Sum.inr j => Φ₂.kraus j

lemma add_apply (Φ₁ Φ₂ : KrausCPMap d_in d_out) (A : Matrix d_in d_in ℂ) :
    (Φ₁.add Φ₂).apply A = Φ₁.apply A + Φ₂.apply A := by
  change (∑ p : Φ₁.ι ⊕ Φ₂.ι, (Φ₁.add Φ₂).kraus p * A * ((Φ₁.add Φ₂).kraus p)ᴴ) =
    Φ₁.apply A + Φ₂.apply A
  rw [Fintype.sum_sum_type]
  rfl

lemma add_dual (Φ₁ Φ₂ : KrausCPMap d_in d_out) (E : Matrix d_out d_out ℂ) :
    (Φ₁.add Φ₂).dual E = Φ₁.dual E + Φ₂.dual E := by
  change (∑ p : Φ₁.ι ⊕ Φ₂.ι, ((Φ₁.add Φ₂).kraus p)ᴴ * E * (Φ₁.add Φ₂).kraus p) =
    Φ₁.dual E + Φ₂.dual E
  rw [Fintype.sum_sum_type]
  rfl

end General

end KrausCPMap

/-! ## 6. Explicit Kraus Constructions: Weighted Partial Trace, Block Embeddings, and CPTP Completion -/

/-- Slice matrix `⟨b|` on the second tensor factor: `(sliceRight m b)_{i, (j, c)} = δ_{i,j} δ_{b,c}`. -/
def sliceRight (m : Type) {n : Type} [DecidableEq m] [DecidableEq n] (b : n) :
    Matrix m (m × n) ℂ :=
  fun i p => if i = p.1 ∧ b = p.2 then 1 else 0

@[simp]
lemma sliceRight_apply (m : Type) {n : Type} [DecidableEq m] [DecidableEq n]
    (b : n) (i : m) (p : m × n) :
    sliceRight m b i p = if i = p.1 ∧ b = p.2 then 1 else 0 := rfl

lemma sliceRight_sandwich_apply {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix (m × n) (m × n) ℂ) (b : n) (i j : m) :
    (sliceRight m b * W * (sliceRight m b)ᴴ) i j = W (i, b) (j, b) := by
  simp only [Matrix.mul_apply, sliceRight_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b]
    · simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb
          have hbc : b ≠ c := Ne.symm hcb
          simp [hbc]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro r _ hri
        refine Finset.sum_eq_zero fun c _ => ?_
        have hir : i ≠ r := Ne.symm hri
        simp [hir]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro c _ hcb
      have hbc : b ≠ c := Ne.symm hcb
      simp [hbc]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro r _ hrj
    refine Finset.sum_eq_zero fun c _ => ?_
    have hjr : j ≠ r := Ne.symm hrj
    simp [hjr]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma sum_sliceRight_conjTranspose_mul_mul {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (E : Matrix m m ℂ) :
    ∑ b : n, (sliceRight m b)ᴴ * E * sliceRight m b = E ⊗ₘ (1 : Matrix n n ℂ) := by
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, sliceRight_apply,
    tensorProd_apply, Matrix.one_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single i₂]
      · simp only [true_and, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro r _ hri; simp [hri]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · intro r _ hri; simp [hri]
      · intro hi; exact absurd (Finset.mem_univ i₂) hi
    · intro c _ hcb; simp [hcb]
    · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
  · simp only [hb, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hcb₂ : c = b₂
    · subst hcb₂
      have hne : c ≠ b₁ := Ne.symm hb
      simp [hne]
    · simp [hcb₂]

/-- Explicit finite-Kraus CP map realizing `Z ↦ Tr_2((I_m ⊗ M) Z)` for any PSD matrix `M`. -/
def weightedPartialTraceCP (m : Type) {n : Type}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPSD M) : KrausCPMap (m × n) m where
  ι := n
  instFintype := inferInstance
  kraus b := sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ psdSqrt hM)

lemma weightedPartialTraceCP_apply (m : Type) {n : Type}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPSD M) (Z : Matrix (m × n) (m × n) ℂ) :
    (weightedPartialTraceCP m hM).apply Z =
      partialTraceRight (((1 : Matrix m m ℂ) ⊗ₘ M) * Z) := by
  let S := psdSqrt hM
  have hSH : Sᴴ = S := psdSqrt_isHermitian hM
  have hSS : S * S = M := psdSqrt_mul_self hM
  change (∑ b : n, (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S)) * Z *
      (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S))ᴴ) =
    partialTraceRight (((1 : Matrix m m ℂ) ⊗ₘ M) * Z)
  let W : Matrix (m × n) (m × n) ℂ :=
    ((1 : Matrix m m ℂ) ⊗ₘ S) * Z * ((1 : Matrix m m ℂ) ⊗ₘ S)
  have hterm : ∀ b : n,
      (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S)) * Z *
        (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S))ᴴ =
      sliceRight m b * W * (sliceRight m b)ᴴ := fun b => by
    rw [conjTranspose_mul, tensorProd_conjTranspose, conjTranspose_one, hSH]
    dsimp [W]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, sliceRight_sandwich_apply]
  have hW : ∀ b : n, W (i, b) (j, b) =
      ∑ c₂ : n, ∑ c₁ : n, S b c₁ * Z (i, c₁) (j, c₂) * S c₂ b := fun b => by
    dsimp [W]
    simp only [Matrix.mul_apply, tensorProd_apply, Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      · intro r _ hri
        have hir : i ≠ r := Ne.symm hri
        simp [hir]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hrj
      refine Finset.sum_eq_zero fun c₂ _ => ?_
      simp [hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hW]
  have hL : ∑ b : n, ∑ c₂ : n, ∑ c₁ : n, S b c₁ * Z (i, c₁) (j, c₂) * S c₂ b =
      ∑ c₂ : n, ∑ c₁ : n, M c₂ c₁ * Z (i, c₁) (j, c₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    have hmul : ∑ b : n, S b c₁ * Z (i, c₁) (j, c₂) * S c₂ b =
        (∑ b : n, S c₂ b * S b c₁) * Z (i, c₁) (j, c₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hmul, ← Matrix.mul_apply, hSS]
  rw [hL]
  simp only [partialTraceRight_apply, Matrix.mul_apply, tensorProd_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    have hir : i ≠ r := Ne.symm hri
    simp [hir]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma weightedPartialTraceCP_dual (m : Type) {n : Type}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPSD M) (E : Matrix m m ℂ) :
    (weightedPartialTraceCP m hM).dual E = E ⊗ₘ M := by
  let S := psdSqrt hM
  have hSH : Sᴴ = S := psdSqrt_isHermitian hM
  have hSS : S * S = M := psdSqrt_mul_self hM
  change (∑ b : n, (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S))ᴴ * E *
      (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S))) = E ⊗ₘ M
  have hfactor : (∑ b : n, (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S))ᴴ * E *
      (sliceRight m b * ((1 : Matrix m m ℂ) ⊗ₘ S))) =
      ((1 : Matrix m m ℂ) ⊗ₘ S) * (∑ b : n, (sliceRight m b)ᴴ * E * sliceRight m b) *
        ((1 : Matrix m m ℂ) ⊗ₘ S) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_mul, tensorProd_conjTranspose, conjTranspose_one, hSH]
    simp only [Matrix.mul_assoc]
  rw [hfactor, sum_sliceRight_conjTranspose_mul_mul, tensorProd_mul, tensorProd_mul]
  simp [hSS]

lemma sum_matUnit_sandwich {d_in d_out : Type}
    [Fintype d_in] [Fintype d_out] [DecidableEq d_in] [DecidableEq d_out]
    (B : Matrix d_in d_in ℂ) :
    ∑ p : d_out × d_in, matUnit p.1 p.2 * B * (matUnit p.1 p.2)ᴴ =
      B.trace • (1 : Matrix d_out d_out ℂ) := by
  ext r c
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, matUnit_conjTranspose, Matrix.mul_apply,
    matUnit_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, mul_one, Matrix.trace, Matrix.diag]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [and_true, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro k _ hkb; simp [hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro a _ har
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => ?_
      have hra : r ≠ a := Ne.symm har
      simp [hra]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · simp only [hrc, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun k _ => ?_
    by_cases hca : c = a
    · subst hca
      simp [hrc]
    · simp [hca]

/-- Explicit finite-Kraus measure-and-prepare CP map `A ↦ Tr(R_eff * A) • ρ₀`
associated with any PSD effect `R_eff` and PSD operator `ρ₀`. -/
def effectMeasurePrepareCP {d_in d_out : Type}
    [Fintype d_in] [Fintype d_out] [DecidableEq d_in] [DecidableEq d_out]
    {R_eff : Matrix d_in d_in ℂ} {ρ₀ : Matrix d_out d_out ℂ}
    (hR : IsPSD R_eff) (hρ : IsPSD ρ₀) : KrausCPMap d_in d_out where
  ι := d_out × d_in
  instFintype := inferInstance
  kraus p := psdSqrt hρ * matUnit p.1 p.2 * psdSqrt hR

lemma effectMeasurePrepareCP_apply {d_in d_out : Type}
    [Fintype d_in] [Fintype d_out] [DecidableEq d_in] [DecidableEq d_out]
    {R_eff : Matrix d_in d_in ℂ} {ρ₀ : Matrix d_out d_out ℂ}
    (hR : IsPSD R_eff) (hρ : IsPSD ρ₀) (A : Matrix d_in d_in ℂ) :
    (effectMeasurePrepareCP hR hρ).apply A = (R_eff * A).trace • ρ₀ := by
  let S := psdSqrt hρ
  let T := psdSqrt hR
  have hSH : Sᴴ = S := psdSqrt_isHermitian hρ
  have hSS : S * S = ρ₀ := psdSqrt_mul_self hρ
  have hTH : Tᴴ = T := psdSqrt_isHermitian hR
  have hTT : T * T = R_eff := psdSqrt_mul_self hR
  change (∑ p : d_out × d_in, (S * matUnit p.1 p.2 * T) * A *
      (S * matUnit p.1 p.2 * T)ᴴ) = (R_eff * A).trace • ρ₀
  let B : Matrix d_in d_in ℂ := T * A * T
  have hfactor : (∑ p : d_out × d_in, (S * matUnit p.1 p.2 * T) * A *
      (S * matUnit p.1 p.2 * T)ᴴ) =
      S * (∑ p : d_out × d_in, matUnit p.1 p.2 * B * (matUnit p.1 p.2)ᴴ) * S := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, hSH, hTH]
    dsimp [B]
    simp only [Matrix.mul_assoc]
  rw [hfactor, sum_matUnit_sandwich, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS]
  have htr : B.trace = (R_eff * A).trace := by
    dsimp [B]
    calc (T * A * T).trace = (T * (T * A)).trace := Matrix.trace_mul_comm (T * A) T
      _ = ((T * T) * A).trace := by rw [Matrix.mul_assoc]
      _ = (R_eff * A).trace := by rw [hTT]
  rw [htr]

lemma effectMeasurePrepareCP_dual_one {d_in d_out : Type}
    [Fintype d_in] [Fintype d_out] [DecidableEq d_in] [DecidableEq d_out]
    {R_eff : Matrix d_in d_in ℂ} {ρ₀ : Matrix d_out d_out ℂ}
    (hR : IsPSD R_eff) (hρ : IsPSD ρ₀) (htr : ρ₀.trace = 1) :
    (effectMeasurePrepareCP hR hρ).dual 1 = R_eff := by
  ext i j
  have h := (effectMeasurePrepareCP hR hρ).trace_apply (matUnit j i)
  rw [effectMeasurePrepareCP_apply, Matrix.trace_smul, htr, smul_eq_mul, mul_one,
    trace_mul_matUnit, trace_mul_matUnit] at h
  exact h.symm

/-- Isometric direct-sum block embedding `ι_k : M_{d k}(ℂ) → M_{Σ k', d k'}(ℂ)`
for multi-outcome quantum instrument completion. -/
def blockEmbedMatrix {K : Type} [DecidableEq K] (d : K → Type) [∀ k, DecidableEq (d k)]
    (k : K) : Matrix (Σ k' : K, d k') (d k) ℂ :=
  fun p j => if h : p.1 = k then (if h ▸ p.2 = j then 1 else 0) else 0

lemma blockEmbedMatrix_conjTranspose_mul_self {K : Type} [Fintype K] [DecidableEq K]
    (d : K → Type) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (k : K) :
    (blockEmbedMatrix d k)ᴴ * blockEmbedMatrix d k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, blockEmbedMatrix, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro r _ hri; simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k' _ hk'
    simp [hk']
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Single-Kraus CP map embedding branch `k` orthogonally into the block direct-sum space. -/
def blockEmbedCP {K : Type} [Fintype K] [DecidableEq K]
    (d : K → Type) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (k : K) :
    KrausCPMap (d k) (Σ k' : K, d k') where
  ι := Unit
  instFintype := inferInstance
  kraus _ := blockEmbedMatrix d k

lemma blockEmbedCP_dual_one {K : Type} [Fintype K] [DecidableEq K]
    (d : K → Type) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (k : K) :
    (blockEmbedCP d k).dual 1 = 1 := by
  change (∑ _ : Unit, (blockEmbedMatrix d k)ᴴ * 1 * blockEmbedMatrix d k) = 1
  simp [blockEmbedMatrix_conjTranspose_mul_self]

end SchurWeylBlock

end
