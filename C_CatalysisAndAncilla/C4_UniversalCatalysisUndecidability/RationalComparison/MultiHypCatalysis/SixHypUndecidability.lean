module

public import MultiHypCatalysis.Basic
public import MultiHypCatalysis.SynergyPhaseHierarchy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Algorithmic Undecidability of Six-Hypothesis Universal Quantum Catalytic Comparison

This module formalizes Pillar III of the multi-hypothesis quantum catalysis theory:
1. **Faithful Rational Pythagorean `(3/5, 4/5)` Embedding `F_2 ↪ SO(3, ℚ)` and
   `F_2 × F_2 ↪ SO(6, ℚ)`**:
   Via mod-5 rank-one matrix reduction and non-vanishing `(1, 1)` trace-coordinate induction on
   non-empty reduced words, proves strict injectivity of `f2ToSO3 : FreeGroup Bool →* SOGroup 3 ℚ`
   and `f2ProdToSO6 : FreeGroup Bool × FreeGroup Bool →* SOGroup 6 ℚ`.
2. **`s`-Slot Frobenius Zero-Amplitude Operator Gadget**:
   On `E = (ℝ^{6×6})^{⊕ s} ⊕ ℝ^2`, constructs orthogonal operators `A` (cyclic slot shift) and `B`
   (slotwise left multiplication by `g_j ∈ SO(6, ℝ)`), together with vectors
   `u = (ι_0 I_6, 3, 0)` (`‖u‖^2 = 15`) and `v(T) = (ι_0 Tᵀ, -2, 3)` (`‖v(T)‖^2 = 19`),
   proving the exact Frobenius dichotomy:
   - Non-returning slot `0` (`σ 0 ≠ 0`): `⟨u, U v⟩ = -6 ≠ 0`;
   - Returning slot `0` with `G ∈ H = ⟨g_0, ..., g_{s-1}⟩`:
     `⟨u, U v⟩ = Tr(G Tᵀ) - 6 = -(1/2) ‖G - T‖_F^2 ≤ 0`;
   - Consequently `(∃ U ∈ ⟨A, B⟩, ⟨u, U v⟩ = 0) ↔ T ∈ H`, while `⟨u, U u⟩ ≥ 3 > 0` and
     `⟨v, U v⟩ ≥ 7 > 0` hold universally for all `U ∈ ⟨A, B⟩`.
3. **Six-Hypothesis Fixed-Dimension Quantum Catalysis Separation & Undecidability Reduction**:
   Constructs the `z = 1/100` six-block strictly positive definite Gram matrix and fixed-dimension
   (`D(s) = 144 s + 10`, independent of `T`) quantum experiment `L(g, T)`, proving single-use
   non-gain, universal word equivalence when `T ∉ H`, explicit auxiliary-catalyst spanning breakdown
   and `> 32×` fixed-task CPTP rate jump when `T ∈ H`, and the computability reduction to the
   finitely generated subgroup membership problem in `F_2 × F_2` (Mihailova's problem).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MultiHypCatalysis

open Matrix BigOperators

/-! ## 1. Faithful Rational Embedding `F_2 ↪ SO(3, ℚ)` and `F_2 × F_2 ↪ SO(6, ℚ)` -/

/-- General real orthogonal matrix group on a finite index type `ι`. -/
structure OrthMat (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mat : Matrix ι ι ℝ
  mul_transpose : mat * matᵀ = 1
  transpose_mul : matᵀ * mat = 1

namespace OrthMat

section Basic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[ext]
lemma ext {A B : OrthMat ι} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; simp at h; subst h; rfl

instance : One (OrthMat ι) where
  one := ⟨1, by simp, by simp⟩

instance : Mul (OrthMat ι) where
  mul A B :=
    ⟨A.mat * B.mat,
      by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.mat,
          B.mul_transpose, Matrix.one_mul, A.mul_transpose],
      by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.matᵀ,
          A.transpose_mul, Matrix.one_mul, B.transpose_mul]⟩

instance : Inv (OrthMat ι) where
  inv A := ⟨A.matᵀ, by simpa using A.transpose_mul, by simpa using A.mul_transpose⟩

@[simp] lemma mat_one : (1 : OrthMat ι).mat = 1 := rfl
@[simp] lemma mat_mul (A B : OrthMat ι) : (A * B).mat = A.mat * B.mat := rfl
@[simp] lemma mat_inv (A : OrthMat ι) : (A⁻¹).mat = A.matᵀ := rfl

instance : Group (OrthMat ι) where
  mul_assoc A B C := ext (Matrix.mul_assoc A.mat B.mat C.mat)
  one_mul A := ext (Matrix.one_mul A.mat)
  mul_one A := ext (Matrix.mul_one A.mat)
  inv_mul_cancel A := ext A.transpose_mul

end Basic
end OrthMat

/-- Special orthogonal group `SO(n, R)` over any commutative ring `R`. -/
structure SOGroup (n : ℕ) (R : Type*) [CommRing R] where
  mat : Matrix (Fin n) (Fin n) R
  mul_transpose : mat * matᵀ = 1
  transpose_mul : matᵀ * mat = 1
  det_eq_one : mat.det = 1

namespace SOGroup

section GroupInst
variable {n : ℕ} {R : Type*} [CommRing R]

@[ext]
lemma ext {A B : SOGroup n R} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; simp at h; subst h; rfl

instance : One (SOGroup n R) where
  one := ⟨1, by simp, by simp, Matrix.det_one⟩

instance : Mul (SOGroup n R) where
  mul A B :=
    ⟨A.mat * B.mat,
      by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.mat,
          B.mul_transpose, Matrix.one_mul, A.mul_transpose],
      by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.matᵀ,
          A.transpose_mul, Matrix.one_mul, B.transpose_mul],
      by rw [Matrix.det_mul, A.det_eq_one, B.det_eq_one, mul_one]⟩

instance : Inv (SOGroup n R) where
  inv A :=
    ⟨A.matᵀ,
      by simpa using A.transpose_mul,
      by simpa using A.mul_transpose,
      by rw [Matrix.det_transpose, A.det_eq_one]⟩

@[simp] lemma mat_one : (1 : SOGroup n R).mat = 1 := rfl
@[simp] lemma mat_mul (A B : SOGroup n R) : (A * B).mat = A.mat * B.mat := rfl
@[simp] lemma mat_inv (A : SOGroup n R) : (A⁻¹).mat = A.matᵀ := rfl

instance : Group (SOGroup n R) where
  mul_assoc A B C := ext (Matrix.mul_assoc A.mat B.mat C.mat)
  one_mul A := ext (Matrix.one_mul A.mat)
  mul_one A := ext (Matrix.mul_one A.mat)
  inv_mul_cancel A := ext A.transpose_mul

end GroupInst

/-- Canonical injective group homomorphism `SO(n, ℚ) →* SO(n, ℝ)`. -/
def ratToReal {n : ℕ} : SOGroup n ℚ →* SOGroup n ℝ where
  toFun A :=
    ⟨A.mat.map (fun q : ℚ => (q : ℝ)),
      by
        ext i j
        have hij := congrFun (congrFun A.mul_transpose i) j
        have hcast : (((A.mat * A.matᵀ) i j : ℚ) : ℝ) = ((1 : Matrix (Fin n) (Fin n) ℚ) i j : ℝ) :=
          congrArg Rat.cast hij
        by_cases h : i = j
        · subst h
          simpa [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul] using hcast
        · simpa [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Matrix.one_apply_ne h] using hcast,
      by
        ext i j
        have hij := congrFun (congrFun A.transpose_mul i) j
        have hcast : (((A.matᵀ * A.mat) i j : ℚ) : ℝ) = ((1 : Matrix (Fin n) (Fin n) ℚ) i j : ℝ) :=
          congrArg Rat.cast hij
        by_cases h : i = j
        · subst h
          simpa [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul] using hcast
        · simpa [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Matrix.one_apply_ne h] using hcast,
      by
        have hd : (A.mat.det : ℝ) = (A.mat.map (fun q : ℚ => (q : ℝ))).det := Rat.cast_det A.mat
        rw [← hd, A.det_eq_one, Rat.cast_one]⟩
  map_one' := by
    apply ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' A B := by
    apply ext
    ext i j
    simp [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]

lemma ratToReal_injective {n : ℕ} : Function.Injective (ratToReal (n := n)) := by
  intro A B h
  apply ext
  ext i j
  have hij := congrFun (congrFun (congrArg SOGroup.mat h) i) j
  simpa [ratToReal] using hij

private lemma reindex_finSumFinEquiv_one {R : Type*} [CommRing R] :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R) = 1 := by
  ext i j
  obtain ⟨s₁, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective i
  obtain ⟨s₂, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective j
  change (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R)
      ((finSumFinEquiv (m := 3) (n := 3)).symm ((finSumFinEquiv (m := 3) (n := 3)) s₁))
      ((finSumFinEquiv (m := 3) (n := 3)).symm ((finSumFinEquiv (m := 3) (n := 3)) s₂)) =
    (1 : Matrix (Fin 6) (Fin 6) R)
      ((finSumFinEquiv (m := 3) (n := 3)) s₁) ((finSumFinEquiv (m := 3) (n := 3)) s₂)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : s₁ = s₂
  · subst h; simp
  · have hne : (finSumFinEquiv (m := 3) (n := 3)) s₁ ≠ (finSumFinEquiv (m := 3) (n := 3)) s₂ :=
      fun heq => h ((finSumFinEquiv (m := 3) (n := 3)).injective heq)
    rw [Matrix.one_apply_ne h, Matrix.one_apply_ne hne]

/-- Block-diagonal group embedding `SO(3, R) × SO(3, R) →* SO(6, R)`. -/
def blockDiag3to6 {R : Type*} [CommRing R] : SOGroup 3 R × SOGroup 3 R →* SOGroup 6 R where
  toFun P :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.1.mat 0 0 P.2.mat),
      by
        have hT : (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks P.1.mat 0 0 P.2.mat))ᵀ =
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks P.1.matᵀ 0 0 P.2.matᵀ) := by
          ext i j
          obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
          obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
          cases s₁ <;> cases s₂ <;> simp
        rw [hT]
        have hmul : Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks P.1.mat 0 0 P.2.mat) *
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks P.1.matᵀ 0 0 P.2.matᵀ) =
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R) := by
          simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
            P.1.mul_transpose, P.2.mul_transpose]
        rw [hmul, reindex_finSumFinEquiv_one],
      by
        have hT : (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks P.1.mat 0 0 P.2.mat))ᵀ =
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks P.1.matᵀ 0 0 P.2.matᵀ) := by
          ext i j
          obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
          obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
          cases s₁ <;> cases s₂ <;> simp
        rw [hT]
        have hmul : Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks P.1.matᵀ 0 0 P.2.matᵀ) *
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks P.1.mat 0 0 P.2.mat) =
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R) := by
          simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
            P.1.transpose_mul, P.2.transpose_mul]
        rw [hmul, reindex_finSumFinEquiv_one],
      by
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
          P.1.det_eq_one, P.2.det_eq_one, mul_one]⟩
  map_one' := by
    apply ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) R) 0 0 1) = 1
    rw [Matrix.fromBlocks_one, reindex_finSumFinEquiv_one]
  map_mul' P Q := by
    apply ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (P.1.mat * Q.1.mat) 0 0 (P.2.mat * Q.2.mat)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.1.mat 0 0 P.2.mat) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q.1.mat 0 0 Q.2.mat)
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

lemma blockDiag3to6_injective {R : Type*} [CommRing R] :
    Function.Injective (blockDiag3to6 (R := R)) := by
  rintro ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ h
  have hval := congrArg SOGroup.mat h
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  refine Prod.ext (ext ?_) (ext ?_)
  · ext i j
    have hij := congrFun (congrFun hval (e (Sum.inl i))) (e (Sum.inl j))
    simpa [blockDiag3to6, e] using hij
  · ext i j
    have hij := congrFun (congrFun hval (e (Sum.inr i))) (e (Sum.inr j))
    simpa [blockDiag3to6, e] using hij

end SOGroup

/-! ### Explicit Scaled Integer `(3, 4, 5)` Rotations and Mod-5 Rank-One Induction -/

/-- `5 * R_x` integer rotation matrix around the `x`-axis (`cos θ = 3/5, sin θ = 4/5`). -/
def intRotX : Matrix (Fin 3) (Fin 3) ℤ :=
  !![5, 0, 0;
     0, 3, -4;
     0, 4, 3]

/-- `5 * R_z` integer rotation matrix around the `z`-axis (`cos θ = 3/5, sin θ = 4/5`). -/
def intRotZ : Matrix (Fin 3) (Fin 3) ℤ :=
  !![3, -4, 0;
     4, 3, 0;
     0, 0, 5]

/-- Rational `x`-axis `(3/5, 4/5)` rotation in `SO(3, ℚ)`. -/
def rotX3 : SOGroup 3 ℚ :=
  ⟨((1 / 5 : ℚ)) • intRotX.map Int.cast,
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [intRotX, Matrix.mul_apply, Fin.sum_univ_three],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [intRotX, Matrix.mul_apply, Fin.sum_univ_three],
    by
      rw [Matrix.det_fin_three]
      norm_num [intRotX]⟩

/-- Rational `z`-axis `(3/5, 4/5)` rotation in `SO(3, ℚ)`. -/
def rotZ3 : SOGroup 3 ℚ :=
  ⟨((1 / 5 : ℚ)) • intRotZ.map Int.cast,
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [intRotZ, Matrix.mul_apply, Fin.sum_univ_three],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [intRotZ, Matrix.mul_apply, Fin.sum_univ_three],
    by
      rw [Matrix.det_fin_three]
      norm_num [intRotZ]⟩

/-- Generator assignment `Bool → SO(3, ℚ)` sending `false ↦ R_x`, `true ↦ R_z`. -/
def f2Gen : Bool → SOGroup 3 ℚ
  | false => rotX3
  | true => rotZ3

/-- Canonical group homomorphism `F_2 = FreeGroup Bool →* SO(3, ℚ)`. -/
def f2ToSO3 : FreeGroup Bool →* SOGroup 3 ℚ :=
  FreeGroup.lift f2Gen

/-- Induced block-diagonal homomorphism `F_2 × F_2 →* SO(6, ℚ)`. -/
def f2ProdToSO6 : FreeGroup Bool × FreeGroup Bool →* SOGroup 6 ℚ :=
  SOGroup.blockDiag3to6.comp (MonoidHom.prodMap f2ToSO3 f2ToSO3)

/-- Induced real block-diagonal homomorphism `F_2 × F_2 →* SO(6, ℝ)`. -/
def f2ProdToSO6Real : FreeGroup Bool × FreeGroup Bool →* SOGroup 6 ℝ :=
  SOGroup.ratToReal.comp f2ProdToSO6

/-- Scaled integer matrix (`× 5`) associated to each signed generator `(axis, sign) : Bool × Bool`. -/
def intGenMat : Bool × Bool → Matrix (Fin 3) (Fin 3) ℤ
  | (false, true) => intRotX
  | (false, false) => intRotXᵀ
  | (true, true) => intRotZ
  | (true, false) => intRotZᵀ

lemma signed_f2Gen_eq_intGenMat (p : Bool × Bool) :
    ((if p.2 then f2Gen p.1 else (f2Gen p.1)⁻¹) : SOGroup 3 ℚ).mat =
      ((1 / 5 : ℚ)) • (intGenMat p).map Int.cast := by
  rcases p with ⟨axis, sgn⟩
  cases axis <;> cases sgn <;>
    (ext i j; simp [f2Gen, rotX3, rotZ3, intGenMat])

lemma f2ToSO3_mk_eq_prod (L : List (Bool × Bool)) :
    f2ToSO3 (FreeGroup.mk L) =
      (L.map (fun p => if p.2 then f2Gen p.1 else (f2Gen p.1)⁻¹)).prod := by
  induction L with
  | nil =>
    change f2ToSO3 1 = 1
    exact map_one f2ToSO3
  | cons p rest ih =>
    have hsplit : FreeGroup.mk (p :: rest) = FreeGroup.mk [p] * FreeGroup.mk rest := rfl
    rw [hsplit, map_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    rcases p with ⟨a, b⟩
    cases b
    · have hstep : FreeGroup.Red.Step ([(a, false), (a, true)]) [] :=
        @FreeGroup.Red.Step.not Bool [] [] a false
      have hinv : FreeGroup.mk [(a, false)] * FreeGroup.of a = 1 :=
        Quot.sound hstep
      have heq : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ :=
        mul_eq_one_iff_eq_inv.mp hinv
      rw [heq, map_inv]
      simp [f2ToSO3]
    · change FreeGroup.lift f2Gen (FreeGroup.of a) = f2Gen a
      simp

lemma list_prod_mat_eq (L : List (SOGroup 3 ℚ)) :
    L.prod.mat = (L.map SOGroup.mat).prod := by
  induction L with
  | nil => rfl
  | cons A rest ih => simp [ih]

lemma five_pow_smul_f2ToSO3_mk (L : List (Bool × Bool)) :
    ((5 : ℚ) ^ L.length) • (f2ToSO3 (FreeGroup.mk L)).mat =
      ((L.map intGenMat).prod).map (Int.cast : ℤ → ℚ) := by
  rw [f2ToSO3_mk_eq_prod]
  induction L with
  | nil =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | cons p rest ih =>
    let tailProd := (rest.map (fun q : Bool × Bool => if q.2 then f2Gen q.1 else (f2Gen q.1)⁻¹)).prod
    change ((5 : ℚ) ^ (rest.length + 1)) •
        (((if p.2 then f2Gen p.1 else (f2Gen p.1)⁻¹) * tailProd).mat) =
      ((intGenMat p * (rest.map intGenMat).prod)).map (Int.cast : ℤ → ℚ)
    rw [pow_succ', SOGroup.mat_mul, signed_f2Gen_eq_intGenMat]
    calc ((5 : ℚ) * (5 : ℚ) ^ rest.length) •
          ((((1 / 5 : ℚ)) • (intGenMat p).map Int.cast) * tailProd.mat)
        = (((5 : ℚ) * (1 / 5 : ℚ)) • (intGenMat p).map Int.cast) *
            (((5 : ℚ) ^ rest.length) • tailProd.mat) := by
            ext i j
            simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (intGenMat p).map Int.cast * ((rest.map intGenMat).prod).map Int.cast := by
            rw [ih]
            norm_num
      _ = ((intGenMat p * (rest.map intGenMat).prod)).map (Int.cast : ℤ → ℚ) := by
            ext i j
            simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- Outer-product rank-one matrix `u vᵀ` over `ZMod 5`. -/
def rankOneZMod5 (u v : Fin 3 → ZMod 5) : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of fun i j => u i * v j

lemma rankOneZMod5_mul (u₁ v₁ u₂ v₂ : Fin 3 → ZMod 5) :
    rankOneZMod5 u₁ v₁ * rankOneZMod5 u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • rankOneZMod5 u₁ v₂ := by
  ext i j
  simp only [rankOneZMod5, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    dotProduct, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Mod-5 column factor `c_p` of `intGenMat p mod 5`. -/
def colVec5 : Bool × Bool → Fin 3 → ZMod 5
  | (false, true) => ![0, 3, 4]
  | (false, false) => ![0, 1, 2]
  | (true, true) => ![3, 4, 0]
  | (true, false) => ![1, 2, 0]

/-- Mod-5 row factor `r_p` of `intGenMat p mod 5`. -/
def rowVec5 : Bool × Bool → Fin 3 → ZMod 5
  | (false, true) => ![0, 1, 2]
  | (false, false) => ![0, 3, 4]
  | (true, true) => ![1, 2, 0]
  | (true, false) => ![3, 4, 0]

/-- Mod-5 reduction of `intGenMat p`. -/
def mod5GenMat (p : Bool × Bool) : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  (intGenMat p).map (Int.cast : ℤ → ZMod 5)

lemma mod5GenMat_eq_rankOne (p : Bool × Bool) :
    mod5GenMat p = rankOneZMod5 (colVec5 p) (rowVec5 p) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;> decide)

lemma rowVec5_dot_colVec5_ne_zero :
    ∀ a b : Bool × Bool, (a.1 = b.1 → a.2 = b.2) → rowVec5 a ⬝ᵥ colVec5 b ≠ 0 := by
  decide

lemma zmod5_mul_ne_zero :
    ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
  decide

lemma colVec5_one_mul_rowVec5_one_ne_zero :
    ∀ (c : ZMod 5) (a b : Bool × Bool),
      c ≠ 0 → c * (colVec5 a 1 * rowVec5 b 1) ≠ 0 := by
  decide

lemma map_intCast_zmod5_prod (L : List (Bool × Bool)) :
    ((L.map intGenMat).prod).map (Int.cast : ℤ → ZMod 5) = (L.map mod5GenMat).prod := by
  induction L with
  | nil =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, ← ih, mod5GenMat]
    ext i j
    simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- **Mod-5 Rank-One Non-Vanishing Lemma for Reduced Words**:
    For every non-empty reduced word `L` in the signed generators of `F_2`, the mod-5 matrix
    product `(L.map mod5GenMat).prod` is a non-zero scalar multiple of `colVec5 head ⊗ rowVec5 last`,
    and in particular its `(1, 1)` entry is non-zero in `ZMod 5`. -/
lemma mod5_reduced_word_prod_rankOne :
    ∀ {L : List (Bool × Bool)}, L ≠ [] → FreeGroup.IsReduced L →
      ∃ (c : ZMod 5) (p_head p_last : Bool × Bool),
        L.head? = some p_head ∧ c ≠ 0 ∧
        (L.map mod5GenMat).prod = c • rankOneZMod5 (colVec5 p_head) (rowVec5 p_last)
  | [], hne, _ => False.elim (hne rfl)
  | [p], _, _ =>
    ⟨1, p, p, rfl, by decide, by simp [mod5GenMat_eq_rankOne]⟩
  | p :: q :: rest, _, hred => by
    rw [FreeGroup.isReduced_cons_cons] at hred
    rcases hred with ⟨hpq, hred_tail⟩
    obtain ⟨c', q_head, p_last, hq_head, hc'_ne, htail_prod⟩ :=
      mod5_reduced_word_prod_rankOne (List.cons_ne_nil q rest) hred_tail
    simp only [List.head?_cons, Option.some.injEq] at hq_head
    subst hq_head
    have hdot_ne : rowVec5 p ⬝ᵥ colVec5 q ≠ 0 := rowVec5_dot_colVec5_ne_zero p q hpq
    refine ⟨c' * (rowVec5 p ⬝ᵥ colVec5 q), p, p_last, rfl,
      zmod5_mul_ne_zero c' _ hc'_ne hdot_ne, ?_⟩
    rw [List.map_cons, List.prod_cons, htail_prod, mod5GenMat_eq_rankOne p,
      Matrix.mul_smul, rankOneZMod5_mul, smul_smul]

lemma isReduced_toWord {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    FreeGroup.IsReduced w.toWord := by
  apply FreeGroup.IsReduced.of_forall_not_step
  intro L₂ hstep
  have hred : FreeGroup.reduce w.toWord = w.toWord := FreeGroup.reduce_toWord w
  generalize hL : w.toWord = L at hstep
  cases hstep
  exact FreeGroup.reduce.not (hred.trans hL)

/-- **Theorem 1a: Faithful Rational Pythagorean `(3/5, 4/5)` Embedding `F_2 ↪ SO(3, ℚ)`**:
    Every non-trivial element of `F_2 = FreeGroup Bool` maps to a non-identity matrix in `SO(3, ℚ)`,
    hence `f2ToSO3 : FreeGroup Bool →* SOGroup 3 ℚ` is strictly injective. -/
theorem f2ToSO3_injective : Function.Injective f2ToSO3 := by
  have htriv : ∀ w : FreeGroup Bool, f2ToSO3 w = 1 → w = 1 := by
    intro w hw
    by_contra hw_ne
    let L := w.toWord
    have hL_ne : L ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw_ne
    have hL_red : FreeGroup.IsReduced L := isReduced_toWord w
    have hmk : FreeGroup.mk L = w := FreeGroup.mk_toWord
    have hprod_rat := five_pow_smul_f2ToSO3_mk L
    rw [hmk, hw, SOGroup.mat_one] at hprod_rat
    have hentry_rat := congrFun (congrFun hprod_rat 1) 1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.map_apply] at hentry_rat
    have hentry_int : ((L.map intGenMat).prod 1 1 : ℤ) = (5 : ℤ) ^ L.length := by
      have hq : (((L.map intGenMat).prod 1 1 : ℤ) : ℚ) = (((5 : ℤ) ^ L.length : ℤ) : ℚ) := by
        push_cast
        exact hentry_rat.symm
      exact Int.cast_injective hq
    have hlen_pos : 1 ≤ L.length := by
      cases hL_eq : L with
      | nil => exact False.elim (hL_ne hL_eq)
      | cons _ _ => simp
    have hmod5_zero : (((L.map intGenMat).prod).map (Int.cast : ℤ → ZMod 5)) 1 1 = 0 := by
      simp only [Matrix.map_apply, hentry_int, Int.cast_pow]
      have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
      rw [h5, zero_pow (by omega : L.length ≠ 0)]
    rw [map_intCast_zmod5_prod] at hmod5_zero
    obtain ⟨c, p_head, p_last, _, hc_ne, hform⟩ := mod5_reduced_word_prod_rankOne hL_ne hL_red
    rw [hform] at hmod5_zero
    simp only [Matrix.smul_apply, rankOneZMod5, Matrix.of_apply, smul_eq_mul] at hmod5_zero
    exact colVec5_one_mul_rowVec5_one_ne_zero c p_head p_last hc_ne hmod5_zero
  intro u v huv
  have h1 : f2ToSO3 (u * v⁻¹) = 1 := by
    rw [map_mul, map_inv, huv, mul_inv_cancel]
  exact mul_inv_eq_one.mp (htriv (u * v⁻¹) h1)

/-- **Theorem 1b: Faithful Block-Diagonal Rational & Real Embeddings `F_2 × F_2 ↪ SO(6)`**. -/
theorem f2ProdToSO6_injective : Function.Injective f2ProdToSO6 := by
  refine SOGroup.blockDiag3to6_injective.comp ?_
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h
  have h' : (f2ToSO3 u₁, f2ToSO3 u₂) = (f2ToSO3 v₁, f2ToSO3 v₂) := h
  injection h' with h1 h2
  exact Prod.ext (f2ToSO3_injective h1) (f2ToSO3_injective h2)

theorem f2ProdToSO6Real_injective : Function.Injective f2ProdToSO6Real :=
  SOGroup.ratToReal_injective.comp f2ProdToSO6_injective

/-- Exact subgroup membership transport under any injective group homomorphism. -/
theorem subgroup_mem_closure_iff_of_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (hφ : Function.Injective φ) (S : Set G₁) (x : G₁) :
    x ∈ Subgroup.closure S ↔ φ x ∈ Subgroup.closure (φ '' S) := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem s hs => exact Subgroup.subset_closure ⟨s, hs, rfl⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  · intro hy
    have hpre : ∀ z ∈ Subgroup.closure (φ '' S), ∃ w ∈ Subgroup.closure S, φ w = z := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem y hy_mem =>
        rcases hy_mem with ⟨s, hs, rfl⟩
        exact ⟨s, Subgroup.subset_closure hs, rfl⟩
      | one => exact ⟨1, Subgroup.one_mem _, map_one φ⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨w₁, hw₁, rfl⟩
        rcases ih₂ with ⟨w₂, hw₂, rfl⟩
        exact ⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂, map_mul φ w₁ w₂⟩
      | inv _ _ ih =>
        rcases ih with ⟨w, hw, rfl⟩
        exact ⟨w⁻¹, Subgroup.inv_mem _ hw, map_inv φ w⟩
    rcases hpre (φ x) hy with ⟨w, hw, hw_eq⟩
    rwa [← hφ hw_eq]

/-! ## 2. `s`-Slot Frobenius Zero-Amplitude Operator Gadget on `E = (ℝ^{6×6})^{⊕ s} ⊕ ℝ^2` -/

/-- Index type of `E = (ℝ^{6×6})^{⊕ s} ⊕ ℝ^2` (dimension `36 s + 2`). -/
abbrev SlotIdx (s : ℕ) := (Fin s × Fin 6 × Fin 6) ⊕ Fin 2

/-- Semidirect slot-permutation and left-multiplication matrix `slotOpMat σ M`:
    moves slot `k` to `σ k` and left-multiplies the `6 × 6` matrix arriving at slot `j` by `(M j).mat`,
    while fixing the `ℝ^2` tail coordinates. -/
def slotOpMat {s : ℕ} (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) :
    Matrix (SlotIdx s) (SlotIdx s) ℝ :=
  Matrix.of fun p q =>
    match p, q with
    | Sum.inl (j, r, c), Sum.inl (k, r', c') =>
        if k = σ.symm j ∧ c = c' then (M j).mat r r' else 0
    | Sum.inr a, Sum.inr b =>
        if a = b then 1 else 0
    | _, _ => 0

lemma slotOpMat_one (s : ℕ) :
    slotOpMat (1 : Equiv.Perm (Fin s)) (fun _ => (1 : SOGroup 6 ℝ)) = 1 := by
  ext p q
  rcases p with ⟨j, r, c⟩ | a <;> rcases q with ⟨k, r', c'⟩ | b
  · change (if k = j ∧ c = c' then (1 : Matrix (Fin 6) (Fin 6) ℝ) r r' else 0) =
      (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ) (Sum.inl (j, r, c)) (Sum.inl (k, r', c'))
    by_cases hjk : k = j
    · subst hjk
      by_cases hcc' : c = c'
      · subst hcc'
        by_cases hrr' : r = r'
        · subst hrr'; simp
        · have hne : (Sum.inl (k, r, c) : SlotIdx s) ≠ Sum.inl (k, r', c) := by
            intro h; injection h with h1; injection h1 with _ h2; injection h2 with h3 _; exact hrr' h3
          simp [Matrix.one_apply_ne hrr', Matrix.one_apply_ne hne]
      · have hne : (Sum.inl (k, r, c) : SlotIdx s) ≠ Sum.inl (k, r', c') := by
          intro h; injection h with h1; injection h1 with _ h2; injection h2 with _ h3; exact hcc' h3
        simp [hcc', Matrix.one_apply_ne hne]
    · have hne : (Sum.inl (j, r, c) : SlotIdx s) ≠ Sum.inl (k, r', c') := by
        intro h; injection h with h1; injection h1 with h2 _; exact hjk h2.symm
      simp [hjk, Matrix.one_apply_ne hne]
  · simp [slotOpMat]
  · simp [slotOpMat]
  · change (if a = b then (1 : ℝ) else 0) =
      (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ) (Sum.inr a) (Sum.inr b)
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (Sum.inr a : SlotIdx s) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
      simp [hab, Matrix.one_apply_ne hne]

lemma slotOpMat_mul {s : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin s))
    (M₁ M₂ : Fin s → SOGroup 6 ℝ) :
    slotOpMat σ₁ M₁ * slotOpMat σ₂ M₂ =
      slotOpMat (σ₁ * σ₂) (fun j => M₁ j * M₂ (σ₁.symm j)) := by
  ext p q
  rcases p with ⟨j₁, r₁, c₁⟩ | a <;> rcases q with ⟨j₃, r₃, c₃⟩ | b
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, slotOpMat,
      Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero, SOGroup.mat_mul]
    rw [Finset.sum_eq_single (σ₁.symm j₁)]
    · have hinner : ∀ x : Fin 6,
          (∑ c₂ : Fin 6,
            (if σ₁.symm j₁ = σ₁.symm j₁ ∧ c₁ = c₂ then (M₁ j₁).mat r₁ x else 0) *
              (if j₃ = σ₂.symm (σ₁.symm j₁) ∧ c₂ = c₃ then (M₂ (σ₁.symm j₁)).mat x r₃ else 0)) =
          if j₃ = (σ₁ * σ₂).symm j₁ ∧ c₁ = c₃ then
            (M₁ j₁).mat r₁ x * (M₂ (σ₁.symm j₁)).mat x r₃
          else 0 := by
        intro x
        rw [Finset.sum_eq_single c₁]
        · have hsymm : (σ₁ * σ₂).symm j₁ = σ₂.symm (σ₁.symm j₁) := rfl
          rw [hsymm]
          by_cases h1 : j₃ = σ₂.symm (σ₁.symm j₁) <;> by_cases h2 : c₁ = c₃ <;> simp [h1, h2]
        · intro c₂ _ hc₂
          have hne : c₁ ≠ c₂ := hc₂.symm
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ c₁))
      rw [Finset.sum_congr rfl fun x _ => hinner x]
      by_cases hcond : j₃ = (σ₁ * σ₂).symm j₁ ∧ c₁ = c₃
      · simp [hcond]
      · simp [hcond]
    · intro j₂ _ hj₂
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c₂ _ => ?_
      simp [hj₂]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, slotOpMat]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, slotOpMat]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, slotOpMat, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro x _ hxa; simp [hxa.symm]
    · intro h; exact False.elim (h (Finset.mem_univ a))

lemma slotOpMat_transpose {s : ℕ} (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) :
    (slotOpMat σ M)ᵀ = slotOpMat σ⁻¹ (fun j => (M (σ j))⁻¹) := by
  ext p q
  rcases p with ⟨j, r, c⟩ | a <;> rcases q with ⟨k, r', c'⟩ | b
  · change (if j = σ.symm k ∧ c' = c then (M k).mat r' r else 0) =
      if k = σ j ∧ c = c' then (M (σ j)).mat r' r else 0
    have hiff : (j = σ.symm k ∧ c' = c) ↔ (k = σ j ∧ c = c') := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; simp, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; simp, h2.symm⟩
    by_cases h : k = σ j ∧ c = c'
    · have h' : j = σ.symm k ∧ c' = c := hiff.mpr h
      split_ifs
      exact congrFun (congrFun (congrArg SOGroup.mat (congrArg M h.1)) r') r
    · have h' : ¬(j = σ.symm k ∧ c' = c) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · simp [slotOpMat]
  · simp [slotOpMat]
  · by_cases hab : a = b
    · subst hab; simp [slotOpMat]
    · have hba : b ≠ a := Ne.symm hab
      simp [slotOpMat, hab, hba]

/-- Bundled orthogonal operator `slotOp σ M : OrthMat (SlotIdx s)`. -/
def slotOp {s : ℕ} (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) : OrthMat (SlotIdx s) :=
  ⟨slotOpMat σ M,
    by
      rw [slotOpMat_transpose, slotOpMat_mul]
      have hM : (fun j => M j * (M (σ (σ.symm j)))⁻¹) = fun _ => (1 : SOGroup 6 ℝ) := by
        ext j; simp
      rw [mul_inv_cancel, hM, slotOpMat_one],
    by
      rw [slotOpMat_transpose, slotOpMat_mul]
      have hM : (fun j => (M (σ j))⁻¹ * M ((σ⁻¹).symm j)) = fun _ => (1 : SOGroup 6 ℝ) := by
        funext j
        change (M (σ j))⁻¹ * M (σ j) = 1
        exact inv_mul_cancel _
      rw [inv_mul_cancel, hM, slotOpMat_one]⟩

lemma slotOp_one (s : ℕ) :
    slotOp (1 : Equiv.Perm (Fin s)) (fun _ => (1 : SOGroup 6 ℝ)) = 1 :=
  OrthMat.ext (slotOpMat_one s)

lemma slotOp_mul {s : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin s)) (M₁ M₂ : Fin s → SOGroup 6 ℝ) :
    slotOp σ₁ M₁ * slotOp σ₂ M₂ =
      slotOp (σ₁ * σ₂) (fun j => M₁ j * M₂ (σ₁.symm j)) :=
  OrthMat.ext (slotOpMat_mul σ₁ σ₂ M₁ M₂)

lemma slotOp_inv {s : ℕ} (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) :
    (slotOp σ M)⁻¹ = slotOp σ⁻¹ (fun j => (M (σ j))⁻¹) :=
  OrthMat.ext (slotOpMat_transpose σ M)

/-- Cyclic shift permutation `j ↦ (j + 1) mod s` on `Fin s`. -/
def cyclicShiftPerm : (s : ℕ) → Equiv.Perm (Fin s)
  | 0 => Equiv.refl (Fin 0)
  | n + 1 =>
    { toFun := fun j => ⟨(j.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      invFun := fun j => ⟨(j.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun j => by
        ext
        dsimp only
        have hj := j.isLt
        have h1 : ((j.val + 1) % (n + 1) + n) % (n + 1) = (j.val + (n + 1)) % (n + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      right_inv := fun j => by
        ext
        dsimp only
        have hj := j.isLt
        have h1 : ((j.val + n) % (n + 1) + 1) % (n + 1) = (j.val + (n + 1)) % (n + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }

lemma cyclicShiftPerm_succ_val (n : ℕ) (x : Fin (n + 1)) :
    ((cyclicShiftPerm (n + 1)) x).val = (x.val + 1) % (n + 1) := rfl

lemma cyclicShiftPerm_pow_zero_slot {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    ((cyclicShiftPerm s ^ m) ⟨0, hs⟩).val = m % s := by
  cases s with
  | zero => omega
  | succ n =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change ((cyclicShiftPerm (n + 1)) ((cyclicShiftPerm (n + 1) ^ m) ⟨0, hs⟩)).val =
        (m + 1) % (n + 1)
      rw [cyclicShiftPerm_succ_val, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Orthogonal cyclic slot-shift operator `A ∈ O(E)`. -/
def slotShiftOrth (s : ℕ) : OrthMat (SlotIdx s) :=
  slotOp (cyclicShiftPerm s) (fun _ => 1)

/-- Orthogonal slotwise left-multiplication operator `B(g) ∈ O(E)`. -/
def slotMultOrth {s : ℕ} (g : Fin s → SOGroup 6 ℝ) : OrthMat (SlotIdx s) :=
  slotOp 1 g

lemma slotShiftOrth_pow (s : ℕ) (m : ℕ) :
    (slotShiftOrth s) ^ m = slotOp (cyclicShiftPerm s ^ m) (fun _ => 1) := by
  induction m with
  | zero => simp [slotOp_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, slotShiftOrth, slotOp_mul]
    congr 1
    ext j; simp

/-- Subgroup `<A, B>` of `OrthMat (SlotIdx s)` generated by `slotShiftOrth s` and `slotMultOrth g`. -/
def gadgetSubgroup {s : ℕ} (g : Fin s → SOGroup 6 ℝ) : Subgroup (OrthMat (SlotIdx s)) :=
  Subgroup.closure ({slotShiftOrth s, slotMultOrth g} : Set (OrthMat (SlotIdx s)))

/-- Every operator `U ∈ <A, B>` has the form `slotOp σ M` with `M j ∈ <g_0, ..., g_{s-1}>`. -/
lemma mem_gadgetSubgroup_decomp {s : ℕ} (g : Fin s → SOGroup 6 ℝ)
    {U : OrthMat (SlotIdx s)} (hU : U ∈ gadgetSubgroup g) :
    ∃ (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ),
      (∀ j : Fin s, M j ∈ Subgroup.closure (Set.range g)) ∧ U = slotOp σ M := by
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨cyclicShiftPerm s, fun _ => 1, fun _ => Subgroup.one_mem _, rfl⟩
    · exact ⟨1, g, fun j => Subgroup.subset_closure (Set.mem_range_self j), rfl⟩
  | one =>
    exact ⟨1, fun _ => 1, fun _ => Subgroup.one_mem _, (slotOp_one s).symm⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, M₁, hM₁, rfl⟩
    rcases ih₂ with ⟨σ₂, M₂, hM₂, rfl⟩
    exact ⟨σ₁ * σ₂, fun j => M₁ j * M₂ (σ₁.symm j),
      fun j => Subgroup.mul_mem _ (hM₁ j) (hM₂ (σ₁.symm j)), slotOp_mul σ₁ σ₂ M₁ M₂⟩
  | inv _ _ ih =>
    rcases ih with ⟨σ, M, hM, rfl⟩
    exact ⟨σ⁻¹, fun j => (M (σ j))⁻¹,
      fun j => Subgroup.inv_mem _ (hM (σ j)), slotOp_inv σ M⟩

/-- Conversely, every `G ∈ <g_0, ..., g_{s-1}>` is realized at slot `0` with trivial shift `σ = 1`
    by some `U ∈ <A, B>`. -/
lemma exists_gadgetSubgroup_slotZero_of_mem_closure {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) {G : SOGroup 6 ℝ}
    (hG : G ∈ Subgroup.closure (Set.range g)) :
    ∃ (U : OrthMat (SlotIdx s)) (M : Fin s → SOGroup 6 ℝ),
      U ∈ gadgetSubgroup g ∧ U = slotOp 1 M ∧ M ⟨0, hs⟩ = G := by
  have hA_mem : slotShiftOrth s ∈ gadgetSubgroup g :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hB_mem : slotMultOrth g ∈ gadgetSubgroup g :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  induction hG using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨m, rfl⟩
    let U := (slotShiftOrth s ^ m.val)⁻¹ * slotMultOrth g * (slotShiftOrth s ^ m.val)
    have hU_mem : U ∈ gadgetSubgroup g :=
      Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hA_mem m.val)) hB_mem)
        (Subgroup.pow_mem _ hA_mem m.val)
    let σ_m := cyclicShiftPerm s ^ m.val
    have hU_eq : U = slotOp 1 (fun j => g (σ_m j)) := by
      dsimp only [U]
      rw [slotShiftOrth_pow, slotOp_inv, slotMultOrth, slotOp_mul, slotOp_mul]
      congr 1
      · simp
      · funext j
        change (1 : SOGroup 6 ℝ)⁻¹ * g (σ_m j) * 1 = g (σ_m j)
        simp
    have hm0 : σ_m ⟨0, hs⟩ = m := by
      ext
      rw [cyclicShiftPerm_pow_zero_slot hs m.val, Nat.mod_eq_of_lt m.isLt]
    exact ⟨U, fun j => g (σ_m j), hU_mem, hU_eq, congrArg g hm0⟩
  | one =>
    exact ⟨1, fun _ => 1, Subgroup.one_mem _, (slotOp_one s).symm, rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨U₁, M₁, hU₁, hEq₁, h0₁⟩
    rcases ih₂ with ⟨U₂, M₂, hU₂, hEq₂, h0₂⟩
    refine ⟨U₁ * U₂, fun j => M₁ j * M₂ j, Subgroup.mul_mem _ hU₁ hU₂, ?_, ?_⟩
    · rw [hEq₁, hEq₂, slotOp_mul, one_mul]; rfl
    · dsimp only; rw [h0₁, h0₂]
  | inv _ _ ih =>
    rcases ih with ⟨U, M, hU, hEq, h0⟩
    refine ⟨U⁻¹, fun j => (M j)⁻¹, Subgroup.inv_mem _ hU, ?_, ?_⟩
    · rw [hEq, slotOp_inv]; simp
    · dsimp only; rw [h0]

/-! ### Source/Target Endpoint Vectors `u = (ι_0 I_6, 3, 0)` and `v(T) = (ι_0 Tᵀ, -2, 3)` -/

/-- Endpoint vector `u = (ι_0 I_6, 3, 0) ∈ E` (`‖u‖^2 = 15`). -/
def uVec (s : ℕ) : SlotIdx s → ℝ
  | Sum.inl (j, r, c) => if j.val = 0 then (if r = c then 1 else 0) else 0
  | Sum.inr 0 => 3
  | Sum.inr 1 => 0

/-- Target endpoint vector `v(T) = (ι_0 Tᵀ, -2, 3) ∈ E` (`‖v(T)‖^2 = 19` for `T ∈ SO(6, ℝ)`). -/
def vVec (s : ℕ) (T : SOGroup 6 ℝ) : SlotIdx s → ℝ
  | Sum.inl (j, r, c) => if j.val = 0 then T.mat c r else 0
  | Sum.inr 0 => -2
  | Sum.inr 1 => 3

lemma uVec_norm_sq {s : ℕ} (hs : 1 ≤ s) :
    uVec s ⬝ᵥ uVec s = 15 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, uVec]
  rw [Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
  · have h6 : (∑ r : Fin 6, ∑ c : Fin 6,
        (if r = c then (1 : ℝ) else 0) * (if r = c then 1 else 0)) = 6 := by
      have hrow : ∀ r : Fin 6,
          (∑ c : Fin 6, (if r = c then (1 : ℝ) else 0) * (if r = c then 1 else 0)) = 1 := by
        intro r
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hcr; simp [hcr.symm]
        · intro h; exact False.elim (h (Finset.mem_univ r))
      simp_rw [hrow]
      norm_num
    simp only [↓reduceIte, h6]
    norm_num
  · intro j _ hj0
    have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    simp [hjv]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma so6_frob_sq (G : SOGroup 6 ℝ) :
    (∑ r : Fin 6, ∑ c : Fin 6, (G.mat r c) ^ 2) = 6 := by
  have htr : Matrix.trace (G.mat * G.matᵀ) = 6 := by
    rw [G.mul_transpose]
    simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at htr
  exact htr

lemma so6_diag_ge_neg_one (G : SOGroup 6 ℝ) (r : Fin 6) :
    (-1 : ℝ) ≤ G.mat r r := by
  have hrow : ∑ c : Fin 6, (G.mat r c) ^ 2 = 1 := by
    have h1 := congrFun (congrFun G.mul_transpose r) r
    simpa [Matrix.mul_apply, ← sq] using h1
  have hle : (G.mat r r) ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun c _ => sq_nonneg (G.mat r c)) (Finset.mem_univ r)
  have habs : |G.mat r r| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    simpa using Real.sqrt_le_sqrt hle
  exact (abs_le.mp habs).1

lemma so6_trace_ge_neg_six (G : SOGroup 6 ℝ) :
    (-6 : ℝ) ≤ Matrix.trace G.mat := by
  simp only [Matrix.trace, Matrix.diag]
  calc (-6 : ℝ)
      = ∑ _r : Fin 6, (-1 : ℝ) := by norm_num
    _ ≤ ∑ r : Fin 6, G.mat r r := Finset.sum_le_sum fun r _ => so6_diag_ge_neg_one G r

lemma vVec_norm_sq {s : ℕ} (hs : 1 ≤ s) (T : SOGroup 6 ℝ) :
    vVec s T ⬝ᵥ vVec s T = 19 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, vVec]
  rw [Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
  · simp only [↓reduceIte, ← sq]
    rw [Finset.sum_comm (f := fun r c => (T.mat c r) ^ 2)]
    rw [so6_frob_sq T]
    norm_num
  · intro j _ hj0
    have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    simp [hjv]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma slotOp_mulVec_inl {s : ℕ} (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ)
    (w : SlotIdx s → ℝ) (j : Fin s) (r c : Fin 6) :
    ((slotOp σ M).mat *ᵥ w) (Sum.inl (j, r, c)) =
      ∑ r' : Fin 6, (M j).mat r r' * w (Sum.inl (σ.symm j, r', c)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    slotOp, slotOpMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (σ.symm j)]
  · refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hcc'; simp [hcc'.symm]
    · intro h; exact False.elim (h (Finset.mem_univ c))
  · intro k _ hk
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c' _ => ?_
    simp [hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma slotOp_mulVec_inr {s : ℕ} (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ)
    (w : SlotIdx s → ℝ) (a : Fin 2) :
    ((slotOp σ M).mat *ᵥ w) (Sum.inr a) = w (Sum.inr a) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, slotOp, slotOpMat, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba.symm]
  · intro h; exact False.elim (h (Finset.mem_univ a))

/-- Exact evaluation of `⟨u, slotOp σ M v(T)⟩`:
    `-6` if `σ 0 ≠ 0`, and `Tr((M 0) Tᵀ) - 6` if `σ 0 = 0`. -/
lemma dot_uVec_slotOp_vVec {s : ℕ} (hs : 1 ≤ s)
    (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    uVec s ⬝ᵥ ((slotOp σ M).mat *ᵥ vVec s T) =
      if σ ⟨0, hs⟩ = ⟨0, hs⟩ then Matrix.trace ((M ⟨0, hs⟩).mat * T.matᵀ) - 6 else -6 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have htail : (∑ a : Fin 2, uVec s (Sum.inr a) * ((slotOp σ M).mat *ᵥ vVec s T) (Sum.inr a)) = -6 := by
    simp [Fin.sum_univ_two, slotOp_mulVec_inr, uVec, vVec]
    norm_num
  rw [htail, Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
  · simp only [uVec, ↓reduceIte, slotOp_mulVec_inl]
    by_cases hret : σ ⟨0, hs⟩ = ⟨0, hs⟩
    · have hinv0 : (σ.symm ⟨0, hs⟩).val = 0 := by
        have h1 : σ.symm ⟨0, hs⟩ = ⟨0, hs⟩ := by
          calc σ.symm ⟨0, hs⟩ = σ.symm (σ ⟨0, hs⟩) := by rw [hret]
            _ = ⟨0, hs⟩ := σ.symm_apply_apply ⟨0, hs⟩
        rw [h1]
      simp only [hret, ↓reduceIte, vVec, hinv0]
      have hslot : (∑ r : Fin 6, ∑ c : Fin 6,
          (if r = c then (1 : ℝ) else 0) * ∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * T.mat c r') =
          Matrix.trace ((M ⟨0, hs⟩).mat * T.matᵀ) := by
        have hrow : ∀ r : Fin 6,
            (∑ c : Fin 6, (if r = c then (1 : ℝ) else 0) *
              ∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * T.mat c r') =
            ∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * T.mat r r' := by
          intro r
          rw [Finset.sum_eq_single r]
          · simp
          · intro c _ hcr; simp [hcr.symm]
          · intro h; exact False.elim (h (Finset.mem_univ r))
        simp_rw [hrow]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hslot]
      ring
    · have hinv_ne : (σ.symm ⟨0, hs⟩).val ≠ 0 := by
        intro hv
        have heq : σ.symm ⟨0, hs⟩ = ⟨0, hs⟩ := Fin.ext hv
        apply hret
        calc σ ⟨0, hs⟩ = σ (σ.symm ⟨0, hs⟩) := by rw [heq]
          _ = ⟨0, hs⟩ := σ.apply_symm_apply ⟨0, hs⟩
      simp [hret, vVec, hinv_ne]
  · intro j _ hj
    have hjv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
    simp [uVec, hjv]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Frobenius identity `Tr(G Tᵀ) - 6 = -(1/2) ∑_{r,c} (G_{rc} - T_{rc})^2` for `G, T ∈ SO(6, ℝ)`. -/
lemma trace_mul_transpose_sub_six_eq_neg_half_frob (G T : SOGroup 6 ℝ) :
    Matrix.trace (G.mat * T.matᵀ) - 6 =
      -(1 / 2 : ℝ) * ∑ r : Fin 6, ∑ c : Fin 6, (G.mat r c - T.mat r c) ^ 2 := by
  have hexp : (∑ r : Fin 6, ∑ c : Fin 6, (G.mat r c - T.mat r c) ^ 2) =
      (∑ r : Fin 6, ∑ c : Fin 6, (G.mat r c) ^ 2) +
      (∑ r : Fin 6, ∑ c : Fin 6, (T.mat r c) ^ 2) -
      2 * (∑ r : Fin 6, ∑ c : Fin 6, G.mat r c * T.mat r c) := by
    have hpt : ∀ r c : Fin 6,
        (G.mat r c - T.mat r c) ^ 2 = (G.mat r c) ^ 2 + (T.mat r c) ^ 2 - 2 * (G.mat r c * T.mat r c) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, so6_frob_sq G, so6_frob_sq T]
  have htr : Matrix.trace (G.mat * T.matᵀ) = ∑ r : Fin 6, ∑ c : Fin 6, G.mat r c * T.mat r c := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  ring

lemma trace_mul_transpose_eq_six_iff (G T : SOGroup 6 ℝ) :
    Matrix.trace (G.mat * T.matᵀ) - 6 = 0 ↔ G = T := by
  rw [trace_mul_transpose_sub_six_eq_neg_half_frob]
  constructor
  · intro h0
    have hsum0 : ∑ r : Fin 6, ∑ c : Fin 6, (G.mat r c - T.mat r c) ^ 2 = 0 := by
      linarith only [h0]
    apply SOGroup.ext
    ext r c
    have hr := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (G.mat i j - T.mat i j))).mp
      hsum0 r (Finset.mem_univ r)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (G.mat r j - T.mat r j))).mp hr c (Finset.mem_univ c)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc)
  · rintro rfl
    simp

/-- Same-endpoint positivity bounds: for EVERY `U = slotOp σ M`,
    `⟨u, U u⟩ ≥ 3 > 0` and `⟨v(T), U v(T)⟩ ≥ 7 > 0`. -/
lemma dot_uVec_slotOp_uVec_ge_three {s : ℕ} (hs : 1 ≤ s)
    (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) :
    (3 : ℝ) ≤ uVec s ⬝ᵥ ((slotOp σ M).mat *ᵥ uVec s) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have htail : (∑ a : Fin 2, uVec s (Sum.inr a) * ((slotOp σ M).mat *ᵥ uVec s) (Sum.inr a)) = 9 := by
    simp [Fin.sum_univ_two, slotOp_mulVec_inr, uVec]
    norm_num
  rw [htail, Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
  · simp only [uVec, ↓reduceIte, slotOp_mulVec_inl]
    by_cases hret : σ ⟨0, hs⟩ = ⟨0, hs⟩
    · have hinv0 : (σ.symm ⟨0, hs⟩).val = 0 := by
        have h1 : σ.symm ⟨0, hs⟩ = ⟨0, hs⟩ := by
          calc σ.symm ⟨0, hs⟩ = σ.symm (σ ⟨0, hs⟩) := by rw [hret]
            _ = ⟨0, hs⟩ := σ.symm_apply_apply ⟨0, hs⟩
        rw [h1]
      simp only [hinv0, ↓reduceIte]
      have hslot : (∑ r : Fin 6, ∑ c : Fin 6,
          (if r = c then (1 : ℝ) else 0) *
            ∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * (if r' = c then 1 else 0)) =
          Matrix.trace (M ⟨0, hs⟩).mat := by
        have hinner : ∀ r c : Fin 6,
            (∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * (if r' = c then (1 : ℝ) else 0)) =
              (M ⟨0, hs⟩).mat r c := by
          intro r c
          rw [Finset.sum_eq_single c]
          · simp
          · intro r' _ hr'; simp [hr']
          · intro h; exact False.elim (h (Finset.mem_univ c))
        simp_rw [hinner]
        have hrow : ∀ r : Fin 6,
            (∑ c : Fin 6, (if r = c then (1 : ℝ) else 0) * (M ⟨0, hs⟩).mat r c) =
              (M ⟨0, hs⟩).mat r r := by
          intro r
          rw [Finset.sum_eq_single r]
          · simp
          · intro c _ hcr; simp [hcr.symm]
          · intro h; exact False.elim (h (Finset.mem_univ r))
        simp_rw [hrow]
        rfl
      rw [hslot]
      have htr := so6_trace_ge_neg_six (M ⟨0, hs⟩)
      linarith only [htr]
    · have hinv_ne : (σ.symm ⟨0, hs⟩).val ≠ 0 := by
        intro hv
        have heq : σ.symm ⟨0, hs⟩ = ⟨0, hs⟩ := Fin.ext hv
        apply hret
        calc σ ⟨0, hs⟩ = σ (σ.symm ⟨0, hs⟩) := by rw [heq]
          _ = ⟨0, hs⟩ := σ.apply_symm_apply ⟨0, hs⟩
      simp [hinv_ne]
      norm_num
  · intro j _ hj
    have hjv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
    simp [uVec, hjv]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma dot_vVec_slotOp_vVec_ge_seven {s : ℕ} (hs : 1 ≤ s)
    (σ : Equiv.Perm (Fin s)) (M : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    (7 : ℝ) ≤ vVec s T ⬝ᵥ ((slotOp σ M).mat *ᵥ vVec s T) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have htail : (∑ a : Fin 2, vVec s T (Sum.inr a) * ((slotOp σ M).mat *ᵥ vVec s T) (Sum.inr a)) = 13 := by
    simp [Fin.sum_univ_two, slotOp_mulVec_inr, vVec]
    norm_num
  rw [htail, Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
  · simp only [vVec, ↓reduceIte, slotOp_mulVec_inl]
    by_cases hret : σ ⟨0, hs⟩ = ⟨0, hs⟩
    · have hinv0 : (σ.symm ⟨0, hs⟩).val = 0 := by
        have h1 : σ.symm ⟨0, hs⟩ = ⟨0, hs⟩ := by
          calc σ.symm ⟨0, hs⟩ = σ.symm (σ ⟨0, hs⟩) := by rw [hret]
            _ = ⟨0, hs⟩ := σ.symm_apply_apply ⟨0, hs⟩
        rw [h1]
      simp only [hinv0, ↓reduceIte]
      have hslot : (∑ r : Fin 6, ∑ c : Fin 6,
          T.mat c r * ∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * T.mat c r') =
          Matrix.trace (M ⟨0, hs⟩).mat := by
        calc (∑ r : Fin 6, ∑ c : Fin 6, T.mat c r * ∑ r' : Fin 6, (M ⟨0, hs⟩).mat r r' * T.mat c r')
            = Matrix.trace ((M ⟨0, hs⟩).mat * (T.matᵀ * T.mat)) := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r' _ => ?_
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = Matrix.trace (M ⟨0, hs⟩).mat := by rw [T.transpose_mul, Matrix.mul_one]
      rw [hslot]
      have htr := so6_trace_ge_neg_six (M ⟨0, hs⟩)
      linarith only [htr]
    · have hinv_ne : (σ.symm ⟨0, hs⟩).val ≠ 0 := by
        intro hv
        have heq : σ.symm ⟨0, hs⟩ = ⟨0, hs⟩ := Fin.ext hv
        apply hret
        calc σ ⟨0, hs⟩ = σ (σ.symm ⟨0, hs⟩) := by rw [heq]
          _ = ⟨0, hs⟩ := σ.apply_symm_apply ⟨0, hs⟩
      simp [hinv_ne]
      norm_num
  · intro j _ hj
    have hjv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
    simp [vVec, hjv]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Theorem 2: `s`-Slot Frobenius Zero-Amplitude Operator Gadget Equivalence**:
    For any `s ≥ 1`, any generator tuple `g : Fin s → SO(6, ℝ)`, and any target `T ∈ SO(6, ℝ)`:
    1. `(∃ U ∈ <A, B>, ⟨u, U v(T)⟩ = 0) ↔ T ∈ <g_0, ..., g_{s-1}>`;
    2. For ALL `U ∈ <A, B>`, `⟨u, U v(T)⟩ ≤ 0`, `⟨u, U u⟩ ≥ 3 > 0`, and `⟨v(T), U v(T)⟩ ≥ 7 > 0`. -/
theorem slot_frobenius_zero_amplitude_iff {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    ((∃ U ∈ gadgetSubgroup g, uVec s ⬝ᵥ (U.mat *ᵥ vVec s T) = 0) ↔
      T ∈ Subgroup.closure (Set.range g)) ∧
    (∀ U ∈ gadgetSubgroup g,
      uVec s ⬝ᵥ (U.mat *ᵥ vVec s T) ≤ 0 ∧
      (3 : ℝ) ≤ uVec s ⬝ᵥ (U.mat *ᵥ uVec s) ∧
      (7 : ℝ) ≤ vVec s T ⬝ᵥ (U.mat *ᵥ vVec s T)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨U, hU, hzero⟩
      obtain ⟨σ, M, hM, rfl⟩ := mem_gadgetSubgroup_decomp g hU
      rw [dot_uVec_slotOp_vVec hs σ M T] at hzero
      by_cases hret : σ ⟨0, hs⟩ = ⟨0, hs⟩
      · simp only [hret, ↓reduceIte] at hzero
        have hGT : M ⟨0, hs⟩ = T := (trace_mul_transpose_eq_six_iff (M ⟨0, hs⟩) T).mp hzero
        rw [← hGT]
        exact hM ⟨0, hs⟩
      · simp [hret] at hzero
    · intro hT
      obtain ⟨U, M, hU, hEq, h0⟩ := exists_gadgetSubgroup_slotZero_of_mem_closure hs g hT
      refine ⟨U, hU, ?_⟩
      rw [hEq, dot_uVec_slotOp_vVec hs 1 M T]
      simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte, h0]
      exact (trace_mul_transpose_eq_six_iff T T).mpr rfl
  · intro U hU
    obtain ⟨σ, M, _, rfl⟩ := mem_gadgetSubgroup_decomp g hU
    refine ⟨?_, dot_uVec_slotOp_uVec_ge_three hs σ M, dot_vVec_slotOp_vVec_ge_seven hs σ M T⟩
    rw [dot_uVec_slotOp_vVec hs σ M T]
    by_cases hret : σ ⟨0, hs⟩ = ⟨0, hs⟩
    · simp only [hret, ↓reduceIte]
      rw [trace_mul_transpose_sub_six_eq_neg_half_frob]
      have hnn : 0 ≤ ∑ r : Fin 6, ∑ c : Fin 6, ((M ⟨0, hs⟩).mat r c - T.mat r c) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hnn]
    · simp [hret]

/-! ## 3. Six-Hypothesis Fixed-Dimension Quantum Experiment `L(g, T)` (`D(s) = 144 s + 10`) -/

/-- Case elimination principle on `Fin 6` avoiding `(fun i => i)` beta-redexes in dependent types. -/
private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨_ + 6, h⟩ => absurd h (by omega)

private lemma matrix_reindex_refl {α β R : Type*} (M : Matrix α β R) :
    Matrix.reindex (Equiv.refl α) (Equiv.refl β) M = M := by
  ext; rfl

/-- Block spaces for the 6 labels: `Fin 1` for endpoints `0, 5`, and `SlotIdx s` for `1, 2, 3, 4`. -/
abbrev BlockSpace (s : ℕ) (i : Fin 6) : Type :=
  match i.val with
  | 0 => Fin 1
  | 5 => Fin 1
  | _ => SlotIdx s

instance instFintypeBlockSpace (s : ℕ) (i : Fin 6) : Fintype (BlockSpace s i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (SlotIdx s))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (SlotIdx s))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (SlotIdx s))
  | ⟨4, _⟩ => inferInstanceAs (Fintype (SlotIdx s))
  | ⟨5, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨_ + 6, h⟩ => absurd h (by omega)

instance instDecidableEqBlockSpace (s : ℕ) (i : Fin 6) : DecidableEq (BlockSpace s i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (SlotIdx s))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (SlotIdx s))
  | ⟨3, _⟩ => inferInstanceAs (DecidableEq (SlotIdx s))
  | ⟨4, _⟩ => inferInstanceAs (DecidableEq (SlotIdx s))
  | ⟨5, _⟩ => inferInstanceAs (DecidableEq (Fin 1))
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-- Default witness element in each block `BlockSpace s i`. -/
def blockDefaultElem (s : ℕ) (i : Fin 6) : BlockSpace s i :=
  match i with
  | ⟨0, _⟩ => (0 : Fin 1)
  | ⟨1, _⟩ => Sum.inr 0
  | ⟨2, _⟩ => Sum.inr 0
  | ⟨3, _⟩ => Sum.inr 0
  | ⟨4, _⟩ => Sum.inr 0
  | ⟨5, _⟩ => (0 : Fin 1)
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-- Block dimension `1` on endpoints `{0, 5}` and `36 s + 2` on internal labels `{1, 2, 3, 4}`. -/
def blockDim (s : ℕ) (i : Fin 6) : ℕ :=
  Fintype.card (BlockSpace s i)

lemma blockDim_pos (s : ℕ) (i : Fin 6) : 0 < blockDim s i :=
  Fintype.card_pos_iff.mpr ⟨blockDefaultElem s i⟩

/-- Computable index bijection `SlotIdx s ≃ Fin (36 * s + 2)` depending only on `s`. -/
def slotIdxEquiv (s : ℕ) : SlotIdx s ≃ Fin (36 * s + 2) :=
  let eSlot : Fin s × Fin 6 × Fin 6 ≃ Fin (36 * s) :=
    (Equiv.prodAssoc (Fin s) (Fin 6) (Fin 6)).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 6))).trans
        (finProdFinEquiv.trans (finCongr (by ring : s * 6 * 6 = 36 * s))))
  (Equiv.sumCongr eSlot (Equiv.refl (Fin 2))).trans finSumFinEquiv

/-- Computable decomposition `Sigma (BlockSpace s) ≃ Fin 1 ⊕ ((Fin 4 × SlotIdx s) ⊕ Fin 1)`. -/
def sigmaBlockSplit (s : ℕ) :
    Sigma (BlockSpace s) ≃ Fin 1 ⊕ ((Fin 4 × SlotIdx s) ⊕ Fin 1) where
  toFun p :=
    match p with
    | ⟨⟨0, _⟩, x⟩ => Sum.inl x
    | ⟨⟨1, _⟩, x⟩ => Sum.inr (Sum.inl (0, x))
    | ⟨⟨2, _⟩, x⟩ => Sum.inr (Sum.inl (1, x))
    | ⟨⟨3, _⟩, x⟩ => Sum.inr (Sum.inl (2, x))
    | ⟨⟨4, _⟩, x⟩ => Sum.inr (Sum.inl (3, x))
    | ⟨⟨5, _⟩, x⟩ => Sum.inr (Sum.inr x)
    | ⟨⟨_ + 6, h⟩, _⟩ => absurd h (by omega)
  invFun q :=
    match q with
    | Sum.inl x => ⟨0, x⟩
    | Sum.inr (Sum.inl (⟨0, _⟩, x)) => ⟨1, x⟩
    | Sum.inr (Sum.inl (⟨1, _⟩, x)) => ⟨2, x⟩
    | Sum.inr (Sum.inl (⟨2, _⟩, x)) => ⟨3, x⟩
    | Sum.inr (Sum.inl (⟨3, _⟩, x)) => ⟨4, x⟩
    | Sum.inr (Sum.inl (⟨_ + 4, h⟩, _)) => absurd h (by omega)
    | Sum.inr (Sum.inr x) => ⟨5, x⟩
  left_inv := by
    rintro ⟨i, x⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro (x | (⟨k, x⟩ | x))
    · rfl
    · fin_cases k <;> rfl
    · rfl

/-- Fixed-dimension computable bijection `Sigma (BlockSpace s) ≃ Fin (144 * s + 10)`,
    completely independent of `g` and `T`. -/
def sixBlockEquiv (s : ℕ) : Sigma (BlockSpace s) ≃ Fin (144 * s + 10) :=
  let eMid : Fin 4 × SlotIdx s ≃ Fin (4 * (36 * s + 2)) :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) (slotIdxEquiv s)).trans finProdFinEquiv
  let eRight : (Fin 4 × SlotIdx s) ⊕ Fin 1 ≃ Fin (4 * (36 * s + 2) + 1) :=
    (Equiv.sumCongr eMid (Equiv.refl (Fin 1))).trans finSumFinEquiv
  (sigmaBlockSplit s).trans
    (((Equiv.sumCongr (Equiv.refl (Fin 1)) eRight).trans finSumFinEquiv).trans
      (finCongr (by ring : 1 + (4 * (36 * s + 2) + 1) = 144 * s + 10)))

/-- Off-diagonal Gram scaling constant `z = 1 / 100`. -/
def gramScale : ℝ := 1 / 100

lemma gramScale_pos : 0 < gramScale := by unfold gramScale; norm_num

/-- Column matrix `w : Matrix ι (Fin 1) ℝ`. -/
def colMat {ι : Type*} (w : ι → ℝ) : Matrix ι (Fin 1) ℝ :=
  Matrix.of fun x _ => w x

/-- Row matrix `wᵀ : Matrix (Fin 1) ι ℝ`. -/
def rowMat {ι : Type*} (w : ι → ℝ) : Matrix (Fin 1) ι ℝ :=
  Matrix.of fun _ x => w x

lemma colMat_transpose {ι : Type*} (w : ι → ℝ) : (colMat w)ᵀ = rowMat w := rfl
lemma rowMat_transpose {ι : Type*} (w : ι → ℝ) : (rowMat w)ᵀ = colMat w := rfl

/-- Orthogonal operator attached to a directed internal label transition `a → b`:
    `2 → 3` gives `A`, `3 → 2` gives `A⁻¹`, `3 → 4` gives `B`, `4 → 3` gives `B⁻¹`,
    and all other pairs give `1`. -/
def internalStepOrth {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (a b : Fin 6) : OrthMat (SlotIdx s) :=
  if a = 2 ∧ b = 3 then slotShiftOrth s
  else if a = 3 ∧ b = 2 then (slotShiftOrth s)⁻¹
  else if a = 3 ∧ b = 4 then slotMultOrth g
  else if a = 4 ∧ b = 3 then (slotMultOrth g)⁻¹
  else 1

lemma internalStepOrth_self {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (a : Fin 6) :
    internalStepOrth g a a = 1 := by
  fin_cases a <;> rfl

lemma internalStepOrth_inv {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (a b : Fin 6) :
    (internalStepOrth g a b)⁻¹ = internalStepOrth g b a := by
  fin_cases a <;> fin_cases b <;> simp [internalStepOrth]

lemma internalStepOrth_transpose {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (a b : Fin 6) :
    (internalStepOrth g a b).matᵀ = (internalStepOrth g b a).mat := by
  rw [← OrthMat.mat_inv, internalStepOrth_inv]

lemma internalStepOrth_mem_gadgetSubgroup {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (a b : Fin 6) :
    internalStepOrth g a b ∈ gadgetSubgroup g := by
  have hA : slotShiftOrth s ∈ gadgetSubgroup g :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hB : slotMultOrth g ∈ gadgetSubgroup g :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  unfold internalStepOrth
  split_ifs
  · exact hA
  · exact Subgroup.inv_mem _ hA
  · exact hB
  · exact Subgroup.inv_mem _ hB
  · exact Subgroup.one_mem _

/-- Rectangular `(i, j)` block of the 6-hypothesis Gram matrix on `BlockSpace s i × BlockSpace s j`. -/
def crossGram {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    (i j : Fin 6) → Matrix (BlockSpace s i) (BlockSpace s j) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | ⟨0, _⟩, ⟨1, _⟩ => gramScale • rowMat (uVec s)
  | ⟨0, _⟩, ⟨2, _⟩ => gramScale • rowMat (uVec s)
  | ⟨0, _⟩, ⟨3, _⟩ => gramScale • rowMat (uVec s)
  | ⟨0, _⟩, ⟨4, _⟩ => gramScale • rowMat (uVec s)
  | ⟨0, _⟩, ⟨5, _⟩ => gramScale • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | ⟨1, _⟩, ⟨0, _⟩ => gramScale • colMat (uVec s)
  | ⟨1, _⟩, ⟨1, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ)
  | ⟨1, _⟩, ⟨2, _⟩ => gramScale • (internalStepOrth g 1 2).mat
  | ⟨1, _⟩, ⟨3, _⟩ => gramScale • (internalStepOrth g 1 3).mat
  | ⟨1, _⟩, ⟨4, _⟩ => gramScale • (internalStepOrth g 1 4).mat
  | ⟨1, _⟩, ⟨5, _⟩ => gramScale • colMat (vVec s T)
  | ⟨2, _⟩, ⟨0, _⟩ => gramScale • colMat (uVec s)
  | ⟨2, _⟩, ⟨1, _⟩ => gramScale • (internalStepOrth g 2 1).mat
  | ⟨2, _⟩, ⟨2, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ)
  | ⟨2, _⟩, ⟨3, _⟩ => gramScale • (internalStepOrth g 2 3).mat
  | ⟨2, _⟩, ⟨4, _⟩ => gramScale • (internalStepOrth g 2 4).mat
  | ⟨2, _⟩, ⟨5, _⟩ => gramScale • colMat (vVec s T)
  | ⟨3, _⟩, ⟨0, _⟩ => gramScale • colMat (uVec s)
  | ⟨3, _⟩, ⟨1, _⟩ => gramScale • (internalStepOrth g 3 1).mat
  | ⟨3, _⟩, ⟨2, _⟩ => gramScale • (internalStepOrth g 3 2).mat
  | ⟨3, _⟩, ⟨3, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ)
  | ⟨3, _⟩, ⟨4, _⟩ => gramScale • (internalStepOrth g 3 4).mat
  | ⟨3, _⟩, ⟨5, _⟩ => gramScale • colMat (vVec s T)
  | ⟨4, _⟩, ⟨0, _⟩ => gramScale • colMat (uVec s)
  | ⟨4, _⟩, ⟨1, _⟩ => gramScale • (internalStepOrth g 4 1).mat
  | ⟨4, _⟩, ⟨2, _⟩ => gramScale • (internalStepOrth g 4 2).mat
  | ⟨4, _⟩, ⟨3, _⟩ => gramScale • (internalStepOrth g 4 3).mat
  | ⟨4, _⟩, ⟨4, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ)
  | ⟨4, _⟩, ⟨5, _⟩ => gramScale • colMat (vVec s T)
  | ⟨5, _⟩, ⟨0, _⟩ => gramScale • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | ⟨5, _⟩, ⟨1, _⟩ => gramScale • rowMat (vVec s T)
  | ⟨5, _⟩, ⟨2, _⟩ => gramScale • rowMat (vVec s T)
  | ⟨5, _⟩, ⟨3, _⟩ => gramScale • rowMat (vVec s T)
  | ⟨5, _⟩, ⟨4, _⟩ => gramScale • rowMat (vVec s T)
  | ⟨5, _⟩, ⟨5, _⟩ => (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | ⟨_ + 6, h⟩, _ => absurd h (by omega)
  | _, ⟨_ + 6, h⟩ => absurd h (by omega)

lemma crossGram_self {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) (i : Fin 6) :
    crossGram g T i i = 1 := by
  revert i; refine fin6_cases rfl rfl rfl rfl rfl rfl

lemma crossGram_transpose {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) (i j : Fin 6) :
    (crossGram g T i j)ᵀ = crossGram g T j i := by
  revert j; revert i
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only [crossGram]
  all_goals first
    | exact Matrix.transpose_one
    | rw [Matrix.transpose_smul, colMat_transpose]
    | rw [Matrix.transpose_smul, rowMat_transpose]
    | rw [Matrix.transpose_smul, internalStepOrth_transpose]
    | rw [Matrix.transpose_smul, Matrix.transpose_one]

/-- Full 6-block real Gram matrix on `Sigma (BlockSpace s)`. -/
def sixBlockGramSigma {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    Matrix (Sigma (BlockSpace s)) (Sigma (BlockSpace s)) ℝ :=
  Matrix.of fun p q => crossGram g T p.1 q.1 p.2 q.2

/-- Reindexed 6-block real Gram matrix on `Fin (144 * s + 10)`. -/
def sixBlockGramReal {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    Matrix (Fin (144 * s + 10)) (Fin (144 * s + 10)) ℝ :=
  Matrix.reindex (sixBlockEquiv s) (sixBlockEquiv s) (sixBlockGramSigma g T)

lemma sixBlockGramReal_symm {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    (a b : Fin (144 * s + 10)) :
    sixBlockGramReal g T a b = sixBlockGramReal g T b a := by
  dsimp [sixBlockGramReal, sixBlockGramSigma]
  let p := (sixBlockEquiv s).symm a
  let q := (sixBlockEquiv s).symm b
  change crossGram g T p.1 q.1 p.2 q.2 = crossGram g T q.1 p.1 q.2 p.2
  rw [← crossGram_transpose g T p.1 q.1]
  rfl

lemma sixBlockGramReal_diag {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    (a : Fin (144 * s + 10)) :
    sixBlockGramReal g T a a = 1 := by
  dsimp [sixBlockGramReal, sixBlockGramSigma]
  let p := (sixBlockEquiv s).symm a
  change crossGram g T p.1 p.1 p.2 p.2 = 1
  rw [crossGram_self]
  exact Matrix.one_apply_eq p.2

/-! ### Strict Positive Definiteness of `sixBlockGramReal` -/

/-- Real bilinear-Hermitian block pairing `∑_{x, y} B_{x y} Re(conj(ξ_x) η_y)`. -/
def blockQuad {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) (ξ : α → ℂ) (η : β → ℂ) : ℝ :=
  ∑ x : α, ∑ y : β, B x y * (star (ξ x) * η y).re

lemma blockQuad_smul {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (B : Matrix α β ℝ) (ξ : α → ℂ) (η : β → ℂ) :
    blockQuad (c • B) ξ η = c * blockQuad B ξ η := by
  unfold blockQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma blockQuad_one {α : Type*} [Fintype α] [DecidableEq α] (ξ : α → ℂ) :
    blockQuad (1 : Matrix α α ℝ) ξ ξ = ∑ x : α, Complex.normSq (ξ x) := by
  unfold blockQuad
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.one_apply_eq, one_mul, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  · intro y _ hyx; simp [Matrix.one_apply_ne (Ne.symm hyx)]
  · intro h; exact False.elim (h (Finset.mem_univ x))

lemma real_orth_mulVec_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    (U : OrthMat α) (r : α → ℝ) :
    ∑ x : α, (∑ y : α, U.mat x y * r y) ^ 2 = ∑ y : α, (r y) ^ 2 := by
  simp_rw [sq]
  change (U.mat *ᵥ r) ⬝ᵥ (U.mat *ᵥ r) = r ⬝ᵥ r
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, U.transpose_mul, Matrix.vecMul_one]

private lemma star_mul_ofReal_mul_re (z₁ z₂ : ℂ) (r : ℝ) :
    (star z₁ * ((r : ℂ) * z₂)).re = r * (star z₁ * z₂).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma blockQuad_orth_ge {α : Type*} [Fintype α] [DecidableEq α]
    (U : OrthMat α) (ξ η : α → ℂ) :
    -((∑ x : α, Complex.normSq (ξ x) + ∑ y : α, Complex.normSq (η y)) / 2) ≤
      blockQuad U.mat ξ η := by
  let ζ : α → ℂ := fun x => ∑ y : α, (U.mat x y : ℂ) * η y
  have hrew : blockQuad U.mat ξ η = ∑ x : α, (star (ξ x) * ζ x).re := by
    unfold blockQuad
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ζ, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => (star_mul_ofReal_mul_re (ξ x) (η y) (U.mat x y)).symm
  have hnorm_ζ : ∑ x : α, Complex.normSq (ζ x) = ∑ y : α, Complex.normSq (η y) := by
    have hpt : ∀ x : α, Complex.normSq (ζ x) =
        (∑ y : α, U.mat x y * (η y).re) ^ 2 + (∑ y : α, U.mat x y * (η y).im) ^ 2 := by
      intro x
      have hre_ζ : (ζ x).re = ∑ y : α, U.mat x y * (η y).re := by
        simp only [ζ, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him_ζ : (ζ x).im = ∑ y : α, U.mat x y * (η y).im := by
        simp only [ζ, Complex.im_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [Complex.normSq_apply, hre_ζ, him_ζ, ← sq, ← sq]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [real_orth_mulVec_norm_sq U (fun y => (η y).re),
      real_orth_mulVec_norm_sq U (fun y => (η y).im), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Complex.normSq_apply, sq]
  have hpt_ge : ∀ x : α,
      -((Complex.normSq (ξ x) + Complex.normSq (ζ x)) / 2) ≤ (star (ξ x) * ζ x).re := by
    intro x
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    nlinarith [sq_nonneg ((ξ x).re + (ζ x).re), sq_nonneg ((ξ x).im + (ζ x).im)]
  rw [hrew]
  calc -((∑ x : α, Complex.normSq (ξ x) + ∑ y : α, Complex.normSq (η y)) / 2)
      = ∑ x : α, -((Complex.normSq (ξ x) + Complex.normSq (ζ x)) / 2) := by
          rw [← hnorm_ζ, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    _ ≤ ∑ x : α, (star (ξ x) * ζ x).re := Finset.sum_le_sum fun x _ => hpt_ge x

/-- Elementary finite real Cauchy-Schwarz inequality on `Fintype`. -/
private lemma real_fintype_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℝ) :
    (∑ x : α, f x * g x) ^ 2 ≤ (∑ x : α, (f x) ^ 2) * (∑ x : α, (g x) ^ 2) := by
  have hlagrange :
      (∑ i : α, ∑ j : α, (f i * g j - f j * g i) ^ 2) =
        2 * ((∑ i : α, (f i) ^ 2) * (∑ j : α, (g j) ^ 2) - (∑ i : α, f i * g i) ^ 2) := by
    have hexp : ∀ i j : α, (f i * g j - f j * g i) ^ 2 =
        (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)) :=
      fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : α, ∑ j : α, (f i) ^ 2 * (g j) ^ 2) =
        (∑ i : α, (f i) ^ 2) * (∑ j : α, (g j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i : α, ∑ j : α, (f j) ^ 2 * (g i) ^ 2) =
        (∑ i : α, (f i) ^ 2) * (∑ j : α, (g j) ^ 2) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : (∑ i : α, ∑ j : α, 2 * ((f i * g i) * (f j * g j))) =
        2 * (∑ i : α, f i * g i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  have hnn : 0 ≤ ∑ i : α, ∑ j : α, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hlagrange, hnn]

lemma blockQuad_rowMat_ge_five {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : w ⬝ᵥ w ≤ 25) (ξ : Fin 1 → ℂ) (η : α → ℂ) :
    -(5 * (∑ x : Fin 1, Complex.normSq (ξ x) + ∑ y : α, Complex.normSq (η y)) / 2) ≤
      blockQuad (rowMat w) ξ η := by
  let β : ℂ := ∑ y : α, (w y : ℂ) * η y
  have hrew : blockQuad (rowMat w) ξ η = (star (ξ 0) * β).re := by
    unfold blockQuad rowMat
    rw [Fin.sum_univ_one]
    simp only [Matrix.of_apply, β, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => (star_mul_ofReal_mul_re (ξ 0) (η y) (w y)).symm
  have hβ_norm : Complex.normSq β ≤ 25 * ∑ y : α, Complex.normSq (η y) := by
    have hre : β.re = ∑ y : α, w y * (η y).re := by
      simp only [β, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have him : β.im = ∑ y : α, w y * (η y).im := by
      simp only [β, Complex.im_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hcs₁ := real_fintype_cauchy_schwarz w (fun y => (η y).re)
    have hcs₂ := real_fintype_cauchy_schwarz w (fun y => (η y).im)
    have hw_sq : (∑ y : α, (w y) ^ 2) ≤ 25 := by
      simpa [dotProduct, ← sq] using hw
    have hsum_η : (∑ y : α, ((η y).re) ^ 2) + (∑ y : α, ((η y).im) ^ 2) =
        ∑ y : α, Complex.normSq (η y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by simp [Complex.normSq_apply, sq]
    have hη_nn : 0 ≤ ∑ y : α, Complex.normSq (η y) :=
      Finset.sum_nonneg fun y _ => Complex.normSq_nonneg (η y)
    have hnb : Complex.normSq β = (β.re) ^ 2 + (β.im) ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hnb, hre, him]
    nlinarith only [hcs₁, hcs₂, hw_sq, hsum_η, hη_nn]
  have hyoung : -(25 * Complex.normSq (ξ 0) + Complex.normSq β) ≤ 10 * (star (ξ 0) * β).re := by
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    nlinarith [sq_nonneg (5 * (ξ 0).re + β.re), sq_nonneg (5 * (ξ 0).im + β.im)]
  rw [hrew, Fin.sum_univ_one]
  linarith only [hβ_norm, hyoung]

lemma blockQuad_colMat_ge_five {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : w ⬝ᵥ w ≤ 25) (ξ : α → ℂ) (η : Fin 1 → ℂ) :
    -(5 * (∑ x : α, Complex.normSq (ξ x) + ∑ y : Fin 1, Complex.normSq (η y)) / 2) ≤
      blockQuad (colMat w) ξ η := by
  have hsym : blockQuad (colMat w) ξ η = blockQuad (rowMat w) η ξ := by
    unfold blockQuad colMat rowMat
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.of_apply, RCLike.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hsym, add_comm (∑ x : α, Complex.normSq (ξ x))]
  exact blockQuad_rowMat_ge_five w hw η ξ

lemma blockQuad_crossGram_offdiag_ge {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {i j : Fin 6} (hij : i ≠ j)
    (ξ : BlockSpace s i → ℂ) (η : BlockSpace s j → ℂ) :
    -((1 / 40 : ℝ) *
        (∑ x : BlockSpace s i, Complex.normSq (ξ x) +
         ∑ y : BlockSpace s j, Complex.normSq (η y))) ≤
      blockQuad (crossGram g T i j) ξ η := by
  have hu25 : uVec s ⬝ᵥ uVec s ≤ 25 := by rw [uVec_norm_sq hs]; norm_num
  have hv25 : vVec s T ⬝ᵥ vVec s T ≤ 25 := by rw [vVec_norm_sq hs T]; norm_num
  have hN_nn : 0 ≤ ∑ x : BlockSpace s i, Complex.normSq (ξ x) +
      ∑ y : BlockSpace s j, Complex.normSq (η y) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have horth_to_40 : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (U : OrthMat α) (a b : α → ℂ),
      0 ≤ ∑ x : α, Complex.normSq (a x) + ∑ y : α, Complex.normSq (b y) →
      -((1 / 40 : ℝ) * (∑ x : α, Complex.normSq (a x) + ∑ y : α, Complex.normSq (b y))) ≤
        blockQuad (gramScale • U.mat) a b := by
    intro α _ _ U a b hnn
    rw [blockQuad_smul]
    have h1 := blockQuad_orth_ge U a b
    unfold gramScale
    linarith only [h1, hnn]
  have hrow_to_40 : ∀ {α : Type} [Fintype α] (w : α → ℝ), w ⬝ᵥ w ≤ 25 →
      ∀ (a : Fin 1 → ℂ) (b : α → ℂ),
      -((1 / 40 : ℝ) * (∑ x : Fin 1, Complex.normSq (a x) + ∑ y : α, Complex.normSq (b y))) ≤
        blockQuad (gramScale • rowMat w) a b := by
    intro α _ w hw a b
    rw [blockQuad_smul]
    have h5 := blockQuad_rowMat_ge_five w hw a b
    unfold gramScale
    linarith only [h5]
  have hcol_to_40 : ∀ {α : Type} [Fintype α] (w : α → ℝ), w ⬝ᵥ w ≤ 25 →
      ∀ (a : α → ℂ) (b : Fin 1 → ℂ),
      -((1 / 40 : ℝ) * (∑ x : α, Complex.normSq (a x) + ∑ y : Fin 1, Complex.normSq (b y))) ≤
        blockQuad (gramScale • colMat w) a b := by
    intro α _ w hw a b
    rw [blockQuad_smul]
    have h5 := blockQuad_colMat_ge_five w hw a b
    unfold gramScale
    linarith only [h5]
  have hmain : ∀ (a b : Fin 6), a ≠ b →
      ∀ (ξ' : BlockSpace s a → ℂ) (η' : BlockSpace s b → ℂ),
        0 ≤ ∑ x : BlockSpace s a, Complex.normSq (ξ' x) +
            ∑ y : BlockSpace s b, Complex.normSq (η' y) →
        -((1 / 40 : ℝ) *
            (∑ x : BlockSpace s a, Complex.normSq (ξ' x) +
             ∑ y : BlockSpace s b, Complex.normSq (η' y))) ≤
          blockQuad (crossGram g T a b) ξ' η' := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro hab ξ' η' hnn
    all_goals try exact False.elim (hab rfl)
    -- Rows/columns involving `uVec` or `vVec`
    all_goals try exact hrow_to_40 (uVec s) hu25 ξ' η'
    all_goals try exact hcol_to_40 (uVec s) hu25 ξ' η'
    all_goals try exact hrow_to_40 (vVec s T) hv25 ξ' η'
    all_goals try exact hcol_to_40 (vVec s T) hv25 ξ' η'
    -- `{0, 5}` scalar identity blocks and `{1..4}` internal orthogonal blocks
    · exact horth_to_40 (1 : OrthMat (Fin 1)) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 1 2) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 1 3) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 1 4) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 2 1) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 2 3) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 2 4) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 3 1) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 3 2) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 3 4) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 4 1) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 4 2) ξ' η' hnn
    · exact horth_to_40 (internalStepOrth g 4 3) ξ' η' hnn
    · exact horth_to_40 (1 : OrthMat (Fin 1)) ξ' η' hnn
  exact hmain i j hij ξ η hN_nn

/-- **Theorem 3a: Strict Positive Definiteness of the 6-Block Fixed-Dimension Gram Matrix**:
    For every `s ≥ 1`, every `g : Fin s → SO(6, ℝ)`, and every `T ∈ SO(6, ℝ)`, the `(144 s + 10) × (144 s + 10)`
    Gram matrix `sixBlockGramReal g T` is strictly positive definite (`Re(ψᴴ G ψ) ≥ (3/4) ‖ψ‖^2 > 0`). -/
theorem isPD_sixBlockGram {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    IsPD ((sixBlockGramReal g T).map Complex.ofReal) := by
  let B := sixBlockGramReal g T
  have hHerm : (B.map Complex.ofReal).IsHermitian := by
    ext a b
    simp only [conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (sixBlockGramReal_symm g T b a)
  refine ⟨hHerm, fun ψ hψ => ?_⟩
  obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hψ
  let e := sixBlockEquiv s
  let φ : (i : Fin 6) → BlockSpace s i → ℂ := fun i x => ψ (e ⟨i, x⟩)
  let N : Fin 6 → ℝ := fun i => ∑ x : BlockSpace s i, Complex.normSq (φ i x)
  have hquad_eq : (vecQuad (B.map Complex.ofReal) ψ).re =
      ∑ i : Fin 6, ∑ j : Fin 6, blockQuad (crossGram g T i j) (φ i) (φ j) := by
    simp only [vecQuad, mulVec, dotProduct, Matrix.map_apply, Pi.star_apply,
      Finset.mul_sum, Complex.re_sum]
    rw [← e.sum_comp]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ x : BlockSpace s i,
        (∑ b : Fin (144 * s + 10),
          (star (ψ (e ⟨i, x⟩)) * ((B (e ⟨i, x⟩) b : ℂ) * ψ b)).re) =
        ∑ j : Fin 6, ∑ y : BlockSpace s j,
          crossGram g T i j x y * (star (φ i x) * φ j y).re := by
      intro x
      rw [← e.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
      have hB : B (e ⟨i, x⟩) (e ⟨j, y⟩) = crossGram g T i j x y := by
        simp [B, sixBlockGramReal, sixBlockGramSigma, e]
      rw [hB]
      have hmul : star (ψ (e ⟨i, x⟩)) * ((crossGram g T i j x y : ℂ) * ψ (e ⟨j, y⟩)) =
          (crossGram g T i j x y : ℂ) * (star (φ i x) * φ j y) := by
        dsimp [φ]; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => rfl
  rw [hquad_eq]
  have hrow_ge : ∀ i : Fin 6,
      N i - ∑ j ∈ Finset.univ.erase i, ((1 / 40 : ℝ) * (N i + N j)) ≤
        ∑ j : Fin 6, blockQuad (crossGram g T i j) (φ i) (φ j) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : blockQuad (crossGram g T i i) (φ i) (φ i) = N i := by
      rw [crossGram_self, blockQuad_one]
    rw [hdiag]
    have hoff : -(∑ j ∈ Finset.univ.erase i, ((1 / 40 : ℝ) * (N i + N j))) ≤
        ∑ j ∈ Finset.univ.erase i, blockQuad (crossGram g T i j) (φ i) (φ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact blockQuad_crossGram_offdiag_ge hs g T hij (φ i) (φ j)
    linarith only [hoff]
  have hsum_ge : (3 / 4 : ℝ) * (∑ i : Fin 6, N i) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, blockQuad (crossGram g T i j) (φ i) (φ j) := by
    have h1 : ∑ i : Fin 6, (N i - ∑ j ∈ Finset.univ.erase i, ((1 / 40 : ℝ) * (N i + N j))) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, blockQuad (crossGram g T i j) (φ i) (φ j) :=
      Finset.sum_le_sum fun i _ => hrow_ge i
    have hsimp : ∑ i : Fin 6, (N i - ∑ j ∈ Finset.univ.erase i, ((1 / 40 : ℝ) * (N i + N j))) =
        (3 / 4 : ℝ) * (∑ i : Fin 6, N i) := by
      simp only [Fin.sum_univ_six]
      have h0 : Finset.univ.erase (0 : Fin 6) = {1, 2, 3, 4, 5} := by decide
      have h1e : Finset.univ.erase (1 : Fin 6) = {0, 2, 3, 4, 5} := by decide
      have h2e : Finset.univ.erase (2 : Fin 6) = {0, 1, 3, 4, 5} := by decide
      have h3e : Finset.univ.erase (3 : Fin 6) = {0, 1, 2, 4, 5} := by decide
      have h4e : Finset.univ.erase (4 : Fin 6) = {0, 1, 2, 3, 5} := by decide
      have h5e : Finset.univ.erase (5 : Fin 6) = {0, 1, 2, 3, 4} := by decide
      rw [h0, h1e, h2e, h3e, h4e, h5e]
      simp
      ring
    linarith only [h1, hsimp]
  have hN_pos : 0 < ∑ i : Fin 6, N i := by
    let p₀ := e.symm idx₀
    have hp₀_ne : φ p₀.1 p₀.2 ≠ 0 := by
      dsimp [φ, p₀]
      rw [e.apply_symm_apply]
      exact hidx₀
    have hi₀_pos : 0 < N p₀.1 :=
      Finset.sum_pos' (fun x _ => Complex.normSq_nonneg (φ p₀.1 x))
        ⟨p₀.2, Finset.mem_univ p₀.2, Complex.normSq_pos.mpr hp₀_ne⟩
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg (φ i x))
      ⟨p₀.1, Finset.mem_univ p₀.1, hi₀_pos⟩
  linarith only [hsum_ge, hN_pos]

/-! ### Construction of `sixBlockExp` and Reduction of `matWordProd` to `chainCrossMat` -/

/-- Orthogonal block projector onto label `i : Fin 6` in `Fin (144 * s + 10)`. -/
def sixBlockProj (s : ℕ) (i : Fin 6) :
    Matrix (Fin (144 * s + 10)) (Fin (144 * s + 10)) ℂ :=
  Matrix.diagonal (fun idx => if ((sixBlockEquiv s).symm idx).1 = i then 1 else 0)

lemma sixBlockProj_mul_apply {s : ℕ}
    (i : Fin 6) (M : Matrix (Fin (144 * s + 10)) (Fin (144 * s + 10)) ℂ)
    (p : Sigma (BlockSpace s)) (c : Fin (144 * s + 10)) :
    (sixBlockProj s i * M) (sixBlockEquiv s p) c =
      if p.1 = i then M (sixBlockEquiv s p) c else 0 := by
  simp only [Matrix.mul_apply, sixBlockProj, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (sixBlockEquiv s p)]
  · simp
  · intro d _ hd
    have hne : sixBlockEquiv s p ≠ d := hd.symm
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma mul_sixBlockProj_apply {s : ℕ}
    (M : Matrix (Fin (144 * s + 10)) (Fin (144 * s + 10)) ℂ) (j : Fin 6)
    (r : Fin (144 * s + 10)) (q : Sigma (BlockSpace s)) :
    (M * sixBlockProj s j) r (sixBlockEquiv s q) =
      if q.1 = j then M r (sixBlockEquiv s q) else 0 := by
  simp only [Matrix.mul_apply, sixBlockProj, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (sixBlockEquiv s q)]
  · simp
  · intro d _ hd
    simp [hd]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- The fixed-dimension (`D(s) = 144 * s + 10`) 6-hypothesis quantum experiment `L(g, T)`. -/
def sixBlockExp {s : ℕ} (hs : 1 ≤ s) (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    Experiment 6 (144 * s + 10) :=
  gramFactorExp (isPD_sixBlockGram hs g T) (sixBlockProj s)
    (fun i => (1 : ℝ) / (blockDim s i : ℝ))

lemma isValidExperiment_sixBlockExp {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    IsValidExperiment (sixBlockExp hs g T) := by
  intro i
  have hdim_pos : (0 : ℝ) < (blockDim s i : ℝ) := Nat.cast_pos.mpr (blockDim_pos s i)
  have hP_psd : IsPSD (sixBlockProj s i) := by
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [sixBlockProj, conjTranspose_apply]
      · simp [sixBlockProj, conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
          Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    · simp only [sixBlockProj, vecQuad, mulVec, dotProduct, Matrix.diagonal_apply,
        Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_nonneg fun idx _ => ?_
      rw [Finset.sum_eq_single idx]
      · by_cases hc : ((sixBlockEquiv s).symm idx).1 = i
        · simp only [↓reduceIte, hc, one_mul]
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg (v idx)
        · simp [hc]
      · intro q _ hq; simp [hq.symm]
      · intro h; exact False.elim (h (Finset.mem_univ idx))
  let R := psdSqrtFactor (isPD_sixBlockGram hs g T).isPSD
  refine ⟨(hP_psd.conj R).smul_real (le_of_lt (one_div_pos.mpr hdim_pos)), ?_⟩
  change Matrix.trace (((1 / (blockDim s i : ℝ) : ℝ) : ℂ) • (R * sixBlockProj s i * Rᴴ)) = 1
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : Matrix.trace (R * sixBlockProj s i * Rᴴ) = (blockDim s i : ℂ) := by
    dsimp only [R]
    rw [trace_psdSqrtFactor_sandwich (isPD_sixBlockGram hs g T).isPSD (sixBlockProj s i)]
    simp only [Matrix.trace, Matrix.diag, sixBlockProj, Matrix.diagonal_mul, Matrix.map_apply]
    have hdiag : ∀ idx : Fin (144 * s + 10),
        (if ((sixBlockEquiv s).symm idx).1 = i then (1 : ℂ) else 0) *
          ((sixBlockGramReal g T idx idx : ℝ) : ℂ) =
        if ((sixBlockEquiv s).symm idx).1 = i then 1 else 0 := by
      intro idx
      rw [sixBlockGramReal_diag]
      simp
    simp_rw [hdiag]
    rw [← (sixBlockEquiv s).sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp [blockDim]
    · intro j _ hji; simp [hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  rw [htr]
  have hneC : (blockDim s i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (blockDim_pos s i))
  push_cast
  exact one_div_mul_cancel hneC

lemma crossGram_exists_nonzero_entry {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    (i j : Fin 6) :
    ∃ (x : BlockSpace s i) (y : BlockSpace s j), crossGram g T i j x y ≠ 0 := by
  have hinr0 : ∀ a b : Fin 6,
      (internalStepOrth g a b).mat (Sum.inr 0) (Sum.inr 0) = 1 := by
    intro a b
    unfold internalStepOrth
    split_ifs <;> simp [slotShiftOrth, slotMultOrth, slotOp, slotOpMat]
  revert j; revert i
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [crossGram]
  -- `(0, 0..5)`
  · exact ⟨(0 : Fin 1), (0 : Fin 1), by norm_num⟩
  · exact ⟨(0 : Fin 1), Sum.inr 0, by norm_num [rowMat, uVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 0, by norm_num [rowMat, uVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 0, by norm_num [rowMat, uVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 0, by norm_num [rowMat, uVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), (0 : Fin 1), by norm_num [gramScale]⟩
  -- `(1, 0..5)`
  · exact ⟨Sum.inr 0, (0 : Fin 1), by norm_num [colMat, uVec, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by simp⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 1, (0 : Fin 1), by norm_num [colMat, vVec, gramScale]⟩
  -- `(2, 0..5)`
  · exact ⟨Sum.inr 0, (0 : Fin 1), by norm_num [colMat, uVec, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by simp⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 1, (0 : Fin 1), by norm_num [colMat, vVec, gramScale]⟩
  -- `(3, 0..5)`
  · exact ⟨Sum.inr 0, (0 : Fin 1), by norm_num [colMat, uVec, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by simp⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 1, (0 : Fin 1), by norm_num [colMat, vVec, gramScale]⟩
  -- `(4, 0..5)`
  · exact ⟨Sum.inr 0, (0 : Fin 1), by norm_num [colMat, uVec, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by norm_num [hinr0, gramScale]⟩
  · exact ⟨Sum.inr 0, Sum.inr 0, by simp⟩
  · exact ⟨Sum.inr 1, (0 : Fin 1), by norm_num [colMat, vVec, gramScale]⟩
  -- `(5, 0..5)`
  · exact ⟨(0 : Fin 1), (0 : Fin 1), by norm_num [gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 1, by norm_num [rowMat, vVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 1, by norm_num [rowMat, vVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 1, by norm_num [rowMat, vVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), Sum.inr 1, by norm_num [rowMat, vVec, gramScale]⟩
  · exact ⟨(0 : Fin 1), (0 : Fin 1), by norm_num⟩

/-- Pairwise non-orthogonality of `sixBlockExp hs g T` for EVERY `T ∈ SO(6, ℝ)`. -/
theorem isPairwiseNonOrthogonal_sixBlockExp {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    IsPairwiseNonOrthogonal (sixBlockExp hs g T) := by
  refine ⟨by omega, isValidExperiment_sixBlockExp hs g T, fun i j => ?_⟩
  let hPD := isPD_sixBlockGram hs g T
  let R := psdSqrtFactor hPD.isPSD
  let G := (sixBlockGramReal g T).map Complex.ofReal
  let ci : ℝ := 1 / (blockDim s i : ℝ)
  let cj : ℝ := 1 / (blockDim s j : ℝ)
  have hci_pos : 0 < ci := one_div_pos.mpr (Nat.cast_pos.mpr (blockDim_pos s i))
  have hcj_pos : 0 < cj := one_div_pos.mpr (Nat.cast_pos.mpr (blockDim_pos s j))
  have htr_prod : Matrix.trace (sixBlockExp hs g T i * sixBlockExp hs g T j) =
      ((ci * cj : ℝ) : ℂ) * Matrix.trace (sixBlockProj s i * G * sixBlockProj s j * G) := by
    change Matrix.trace (((ci : ℂ) • (R * sixBlockProj s i * Rᴴ)) *
        ((cj : ℂ) • (R * sixBlockProj s j * Rᴴ))) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    · push_cast; rfl
    · have hassoc : (R * sixBlockProj s i * Rᴴ) * (R * sixBlockProj s j * Rᴴ) =
          R * (sixBlockProj s i * (Rᴴ * R) * sixBlockProj s j) * Rᴴ := by
        simp [Matrix.mul_assoc]
      rw [hassoc, psdSqrtFactor_conjTranspose_mul hPD.isPSD]
      rw [trace_psdSqrtFactor_sandwich hPD.isPSD
        (sixBlockProj s i * G * sixBlockProj s j)]
  rw [htr_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_pos (mul_pos hci_pos hcj_pos)
  have htr_frob : (Matrix.trace (sixBlockProj s i * G * sixBlockProj s j * G)).re =
      ∑ x : BlockSpace s i, ∑ y : BlockSpace s j, (crossGram g T i j x y) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [← (sixBlockEquiv s).sum_comp, Fintype.sum_sigma]
    have hdiag_term : ∀ (i' : Fin 6) (x : BlockSpace s i'),
        (((sixBlockProj s i * G * sixBlockProj s j * G)
          (sixBlockEquiv s ⟨i', x⟩) (sixBlockEquiv s ⟨i', x⟩))).re =
        if hi' : i' = i then
          ∑ y : BlockSpace s j, (crossGram g T i j (hi' ▸ x) y) ^ 2
        else 0 := by
      intro i' x
      rw [Matrix.mul_apply, ← (sixBlockEquiv s).sum_comp, Fintype.sum_sigma]
      simp_rw [mul_sixBlockProj_apply, sixBlockProj_mul_apply]
      by_cases hi' : i' = i
      · subst hi'
        simp only [↓reduceIte, ↓reduceDIte, Complex.re_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp only [↓reduceIte]
          have hG1 : G (sixBlockEquiv s ⟨i', x⟩) (sixBlockEquiv s ⟨j, y⟩) =
              (crossGram g T i' j x y : ℂ) := by
            simp [G, sixBlockGramReal, sixBlockGramSigma]
          have hG2 : G (sixBlockEquiv s ⟨j, y⟩) (sixBlockEquiv s ⟨i', x⟩) =
              (crossGram g T i' j x y : ℂ) := by
            simp [G, sixBlockGramReal, sixBlockGramSigma, ← crossGram_transpose g T i' j]
          rw [hG1, hG2]
          norm_cast
          ring
        · intro j' _ hj'
          exact Finset.sum_eq_zero fun y _ => by simp [hj']
        · intro h; exact False.elim (h (Finset.mem_univ j))
      · simp [hi']
    simp_rw [hdiag_term]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun x _ => by simp [hi']
    · intro h; exact False.elim (h (Finset.mem_univ i))
  rw [htr_frob]
  obtain ⟨x₀, y₀, hxy₀⟩ := crossGram_exists_nonzero_entry g T i j
  exact Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _)
    ⟨x₀, Finset.mem_univ x₀,
      Finset.sum_pos' (fun y _ => sq_nonneg _)
        ⟨y₀, Finset.mem_univ y₀, sq_pos_of_ne_zero hxy₀⟩⟩

/-- Rectangular cross-Gram chain product `crossGram i m_1 * crossGram m_1 m_2 * ⋯ * crossGram m_k j`
    for a word `i :: mid ++ [j]` of length `≥ 2`. -/
def chainCrossMat {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    (i : Fin 6) → List (Fin 6) → (j : Fin 6) → Matrix (BlockSpace s i) (BlockSpace s j) ℝ
  | i, [], j => crossGram g T i j
  | i, k :: rest, j => crossGram g T i k * chainCrossMat g T k rest j

lemma chainCrossMat_append {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    ∀ (m₁ : List (Fin 6)) (i k j : Fin 6) (m₂ : List (Fin 6)),
      chainCrossMat g T i (m₁ ++ k :: m₂) j =
        chainCrossMat g T i m₁ k * chainCrossMat g T k m₂ j
  | [], i, k, j, m₂ => rfl
  | r :: m₁, i, k, j, m₂ => by
    simp only [List.cons_append, chainCrossMat]
    rw [chainCrossMat_append g T m₁ r k j m₂, Matrix.mul_assoc]

/-- Exact block entry formula for `gramChainProd` on `sixBlockGramReal`:
    for `w = i :: (mid ++ [j])`, `(gramChainProd G P w) (e ⟨a, x⟩) (e ⟨b, y⟩)` vanishes unless
    `a = i` and `b = j`, where it equals `((chainCrossMat g T i mid j x y : ℝ) : ℂ)`. -/
lemma gramChainProd_sixBlock_entry {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    ∀ (mid : List (Fin 6)) (i j : Fin 6) (p q : Sigma (BlockSpace s)),
      gramChainProd ((sixBlockGramReal g T).map Complex.ofReal) (sixBlockProj s)
          (i :: (mid ++ [j]))
          ((sixBlockEquiv s) p) ((sixBlockEquiv s) q) =
        if hi : p.1 = i then
          if hj : q.1 = j then
            ((chainCrossMat g T i mid j (hi ▸ p.2) (hj ▸ q.2) : ℝ) : ℂ)
          else 0
        else 0
  | [], i, j, ⟨a, x⟩, ⟨b, y⟩ => by
    let G := (sixBlockGramReal g T).map Complex.ofReal
    change ((sixBlockProj s i * G) * sixBlockProj s j)
        (sixBlockEquiv s ⟨a, x⟩) (sixBlockEquiv s ⟨b, y⟩) = _
    rw [mul_sixBlockProj_apply, sixBlockProj_mul_apply]
    by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · subst hbj
        simp [G, sixBlockGramReal, sixBlockGramSigma, chainCrossMat]
      · simp [hbj]
    · by_cases hbj : b = j <;> simp [hai, hbj]
  | k :: mid, i, j, ⟨a, x⟩, ⟨b, y⟩ => by
    let G := (sixBlockGramReal g T).map Complex.ofReal
    let R_tail := gramChainProd G (sixBlockProj s) (k :: (mid ++ [j]))
    change ((sixBlockProj s i * G) * R_tail)
        (sixBlockEquiv s ⟨a, x⟩) (sixBlockEquiv s ⟨b, y⟩) = _
    rw [Matrix.mul_apply]
    simp_rw [sixBlockProj_mul_apply]
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte, ↓reduceDIte]
      rw [← (sixBlockEquiv s).sum_comp, Fintype.sum_sigma]
      have hterm : ∀ (c : Fin 6) (z : BlockSpace s c),
          G (sixBlockEquiv s ⟨a, x⟩) (sixBlockEquiv s ⟨c, z⟩) *
            R_tail (sixBlockEquiv s ⟨c, z⟩) (sixBlockEquiv s ⟨b, y⟩) =
            if hck : c = k then
              if hbj : b = j then
                ((crossGram g T a k x (hck ▸ z) *
                  chainCrossMat g T k mid j (hck ▸ z) (hbj ▸ y) : ℝ) : ℂ)
              else 0
            else 0 := by
        intro c z
        have ih := gramChainProd_sixBlock_entry g T mid k j ⟨c, z⟩ ⟨b, y⟩
        change R_tail (sixBlockEquiv s ⟨c, z⟩) (sixBlockEquiv s ⟨b, y⟩) = _ at ih
        rw [ih]
        by_cases hck : c = k
        · subst hck
          by_cases hbj : b = j
          · subst hbj
            simp only [↓reduceDIte]
            have hG : G (sixBlockEquiv s ⟨a, x⟩) (sixBlockEquiv s ⟨c, z⟩) =
                (crossGram g T a c x z : ℂ) := by
              simp [G, sixBlockGramReal, sixBlockGramSigma]
            rw [hG]
            push_cast
            rfl
          · simp [hbj]
        · simp [hck]
      simp_rw [hterm]
      rw [Finset.sum_eq_single k]
      · by_cases hbj : b = j
        · subst hbj
          simp only [↓reduceDIte, chainCrossMat, Matrix.mul_apply]
          push_cast
          rfl
        · simp [hbj]
      · intro c _ hck
        exact Finset.sum_eq_zero fun z _ => by simp [hck]
      · intro h; exact False.elim (h (Finset.mem_univ k))
    · simp [hai]

/-- Equivalence between `matWordProd (sixBlockExp hs g T) (i :: mid ++ [j]) ≠ 0` and
    `chainCrossMat g T i mid j ≠ 0`. -/
theorem matWordProd_sixBlockExp_two_or_more_ne_zero_iff {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    (i j : Fin 6) (mid : List (Fin 6)) :
    matWordProd (sixBlockExp hs g T) (i :: (mid ++ [j])) ≠ 0 ↔
      chainCrossMat g T i mid j ≠ 0 := by
  have hc_pos : ∀ k : Fin 6, 0 < (1 : ℝ) / (blockDim s k : ℝ) :=
    fun k => one_div_pos.mpr (Nat.cast_pos.mpr (blockDim_pos s k))
  unfold sixBlockExp
  rw [matWordProd_gramFactorExp_ne_zero_iff (isPD_sixBlockGram hs g T)
    (sixBlockProj s) hc_pos (List.cons_ne_nil i (mid ++ [j]))]
  constructor
  · intro hC hM0
    apply hC
    ext idx₁ idx₂
    obtain ⟨p, rfl⟩ := (sixBlockEquiv s).surjective idx₁
    obtain ⟨q, rfl⟩ := (sixBlockEquiv s).surjective idx₂
    rw [gramChainProd_sixBlock_entry g T mid i j p q, hM0]
    by_cases hp : p.1 = i <;> by_cases hq : q.1 = j <;> simp [hp, hq]
  · intro hM hC0
    apply hM
    ext x y
    have hent := gramChainProd_sixBlock_entry g T mid i j ⟨i, x⟩ ⟨j, y⟩
    rw [hC0] at hent
    simp only [Matrix.zero_apply, ↓reduceDIte] at hent
    exact Complex.ofReal_eq_zero.mp hent.symm

lemma matWordProd_sixBlockExp_singleton_ne_zero {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) (i : Fin 6) :
    matWordProd (sixBlockExp hs g T) [i] ≠ 0 := by
  have hc_pos : ∀ k : Fin 6, 0 < (1 : ℝ) / (blockDim s k : ℝ) :=
    fun k => one_div_pos.mpr (Nat.cast_pos.mpr (blockDim_pos s k))
  unfold sixBlockExp
  rw [matWordProd_gramFactorExp_ne_zero_iff (isPD_sixBlockGram hs g T)
    (sixBlockProj s) hc_pos (List.cons_ne_nil i [])]
  intro h0
  let idx₀ := (sixBlockEquiv s) ⟨i, blockDefaultElem s i⟩
  have hent := congrFun (congrFun h0 idx₀) idx₀
  simp [gramChainProd, sixBlockProj, idx₀] at hent

/-- **Theorem 3b (Single-Use Non-Gain)**:
    Regardless of whether `T ∈ H` or `T ∉ H`, `sixBlockExp hs g T` always admits the non-zero
    6-color spanning word `[0, 5, 1, 2, 3, 4]` (hence `HasSpanningWord (sixBlockExp hs g T)`). -/
theorem sixBlockExp_universal_spanning_word {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    IsSpanningWord ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ∧
    matWordProd (sixBlockExp hs g T) ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ≠ 0 ∧
    HasSpanningWord (sixBlockExp hs g T) := by
  have hspan : IsSpanningWord ([0, 5, 1, 2, 3, 4] : List (Fin 6)) := by
    intro i; fin_cases i <;> decide
  have hne : matWordProd (sixBlockExp hs g T) ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ≠ 0 := by
    change matWordProd (sixBlockExp hs g T) (0 :: ([5, 1, 2, 3] ++ [4])) ≠ 0
    rw [matWordProd_sixBlockExp_two_or_more_ne_zero_iff hs g T 0 4 [5, 1, 2, 3]]
    intro h0
    have hAB_fix : ∀ (M : OrthMat (SlotIdx s)) (σ : Equiv.Perm (Fin s))
        (F : Fin s → SOGroup 6 ℝ), M = slotOp σ F →
        ∀ p : SlotIdx s, M.mat p (Sum.inr 1) = if p = Sum.inr 1 then 1 else 0 := by
      intro M σ F hEq p
      rw [hEq]
      rcases p with ⟨j, r, c⟩ | a
      · simp [slotOp, slotOpMat]
      · fin_cases a <;> simp [slotOp, slotOpMat]
    have hB_col := hAB_fix (internalStepOrth g 3 4) 1 g rfl
    have hA_col := hAB_fix (internalStepOrth g 2 3) (cyclicShiftPerm s) (fun _ => 1) rfl
    have h12_col : ∀ p : SlotIdx s,
        (internalStepOrth g 1 2).mat p (Sum.inr 1) = if p = Sum.inr 1 then 1 else 0 := by
      intro p
      change (1 : Matrix (SlotIdx s) (SlotIdx s) ℝ) p (Sum.inr 1) = _
      by_cases hp : p = Sum.inr 1
      · subst hp; simp
      · simp [hp, Matrix.one_apply_ne hp]
    have hent :
        ((gramScale • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          ((gramScale • rowMat (vVec s T)) *
            ((gramScale • (internalStepOrth g 1 2).mat) *
              ((gramScale • (internalStepOrth g 2 3).mat) *
                (gramScale • (internalStepOrth g 3 4).mat))))) (0 : Fin 1) (Sum.inr 1) = 0 :=
      congrFun (congrFun h0 (0 : Fin 1)) (Sum.inr 1)
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at hent
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hent
    have h3 : (∑ x : SlotIdx s,
        (gramScale * (internalStepOrth g 2 3).mat (Sum.inr 1) x) *
          (gramScale * (internalStepOrth g 3 4).mat x (Sum.inr 1))) = gramScale ^ 2 := by
      simp_rw [hB_col]
      rw [Finset.sum_eq_single (Sum.inr 1)]
      · simp [hA_col]; ring
      · intro x _ hx; simp [hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h3_zero : ∀ p : SlotIdx s, p ≠ Sum.inr 1 →
        (∑ x : SlotIdx s,
          (gramScale * (internalStepOrth g 2 3).mat p x) *
            (gramScale * (internalStepOrth g 3 4).mat x (Sum.inr 1))) = 0 := by
      intro p hp
      simp_rw [hB_col]
      rw [Finset.sum_eq_single (Sum.inr 1)]
      · simp [hA_col, hp]
      · intro x _ hx; simp [hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : (∑ y : SlotIdx s,
        (gramScale * (internalStepOrth g 1 2).mat (Sum.inr 1) y) *
          (∑ x : SlotIdx s,
            (gramScale * (internalStepOrth g 2 3).mat y x) *
              (gramScale * (internalStepOrth g 3 4).mat x (Sum.inr 1)))) = gramScale ^ 3 := by
      rw [Finset.sum_eq_single (Sum.inr 1)]
      · rw [h3, h12_col]; simp; ring
      · intro y _ hy; rw [h3_zero y hy, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2_zero : ∀ q : SlotIdx s, q ≠ Sum.inr 1 →
        (∑ y : SlotIdx s,
          (gramScale * (internalStepOrth g 1 2).mat q y) *
            (∑ x : SlotIdx s,
              (gramScale * (internalStepOrth g 2 3).mat y x) *
                (gramScale * (internalStepOrth g 3 4).mat x (Sum.inr 1)))) = 0 := by
      intro q hq
      rw [Finset.sum_eq_single (Sum.inr 1)]
      · rw [h12_col]; simp [hq]
      · intro y _ hy; rw [h3_zero y hy, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h1 : (∑ q : SlotIdx s,
        (gramScale * rowMat (vVec s T) 0 q) *
          (∑ y : SlotIdx s,
            (gramScale * (internalStepOrth g 1 2).mat q y) *
              (∑ x : SlotIdx s,
                (gramScale * (internalStepOrth g 2 3).mat y x) *
                  (gramScale * (internalStepOrth g 3 4).mat x (Sum.inr 1))))) =
        3 * gramScale ^ 4 := by
      rw [Finset.sum_eq_single (Sum.inr 1)]
      · rw [h2]; simp [rowMat, vVec]; ring
      · intro q _ hq; rw [h2_zero q hq, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1] at hent
    have hpos : 0 < gramScale * (3 * gramScale ^ 4) := by
      have hz := gramScale_pos
      positivity
    linarith only [hent, hpos]
  exact ⟨hspan, hne, ⟨[0, 5, 1, 2, 3, 4], hspan, hne⟩⟩

/-! ### Direction 1 (`T ∉ H`): Universal Non-Vanishing of ALL Words of `sixBlockExp` -/

/-- Endpoint indicator on `Fin 6`: `true` on `{0, 5}`, `false` on `{1, 2, 3, 4}`. -/
def isEndpoint6 (i : Fin 6) : Bool :=
  (i == 0) || (i == 5)

/-- Canonical trivial identification `BlockSpace s i ≃ SlotIdx s` for internal `i ∈ {1, 2, 3, 4}`. -/
def internalBlockEquiv (s : ℕ) (i : Fin 6) (hi : isEndpoint6 i = false) :
    BlockSpace s i ≃ SlotIdx s :=
  match i, hi with
  | ⟨0, _⟩, h => False.elim (by simp [isEndpoint6] at h)
  | ⟨1, _⟩, _ => Equiv.refl (SlotIdx s)
  | ⟨2, _⟩, _ => Equiv.refl (SlotIdx s)
  | ⟨3, _⟩, _ => Equiv.refl (SlotIdx s)
  | ⟨4, _⟩, _ => Equiv.refl (SlotIdx s)
  | ⟨5, _⟩, h => False.elim (by simp [isEndpoint6] at h)
  | ⟨_ + 6, hlt⟩, _ => absurd hlt (by omega)

lemma internal_crossGram_reindex {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {i j : Fin 6} (hi : isEndpoint6 i = false) (hj : isEndpoint6 j = false) :
    Matrix.reindex (internalBlockEquiv s i hi) (internalBlockEquiv s j hj)
        (crossGram g T i j) =
      (if i = j then (1 : ℝ) else gramScale) • (internalStepOrth g i j).mat := by
  have hmain : ∀ (a b : Fin 6) (ha : isEndpoint6 a = false) (hb : isEndpoint6 b = false),
      Matrix.reindex (internalBlockEquiv s a ha) (internalBlockEquiv s b hb)
          (crossGram g T a b) =
        (if a = b then (1 : ℝ) else gramScale) • (internalStepOrth g a b).mat := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro ha hb
    all_goals try (exfalso; simp [isEndpoint6] at ha; done)
    all_goals try (exfalso; simp [isEndpoint6] at hb; done)
    all_goals
      ext x y
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, internalBlockEquiv,
        crossGram, internalStepOrth]
      first | rfl | exact (one_mul _).symm
  exact hmain i j hi hj

/-- Any purely internal chain `i → mid → j` (`i, j` and all elements of `mid` in `{1, 2, 3, 4}`)
    evaluates to `c • U.mat` for some scalar `c > 0` and operator `U ∈ gadgetSubgroup g`. -/
lemma internal_chainCrossMat_eq_smul_orth {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ) :
    ∀ (mid : List (Fin 6)), (∀ k ∈ mid, isEndpoint6 k = false) →
      ∀ {i j : Fin 6} (hi : isEndpoint6 i = false) (hj : isEndpoint6 j = false),
        ∃ (c : ℝ) (U : OrthMat (SlotIdx s)),
          0 < c ∧ U ∈ gadgetSubgroup g ∧
          Matrix.reindex (internalBlockEquiv s i hi) (internalBlockEquiv s j hj)
              (chainCrossMat g T i mid j) = c • U.mat
  | [], _, i, j, hi, hj => by
    refine ⟨if i = j then 1 else gramScale, internalStepOrth g i j, ?_,
      internalStepOrth_mem_gadgetSubgroup g i j, ?_⟩
    · by_cases hij : i = j
      · simp [hij]
      · simp [hij, gramScale_pos]
    · simpa [chainCrossMat] using internal_crossGram_reindex g T hi hj
  | k :: rest, hmid, i, j, hi, hj => by
    have hk : isEndpoint6 k = false := hmid k List.mem_cons_self
    have hrest : ∀ m ∈ rest, isEndpoint6 m = false :=
      fun m hm => hmid m (List.mem_cons_of_mem _ hm)
    obtain ⟨c', U', hc', hU', htail⟩ :=
      internal_chainCrossMat_eq_smul_orth g T rest hrest hk hj
    let c₁ : ℝ := if i = k then 1 else gramScale
    have hc₁_pos : 0 < c₁ := by
      dsimp [c₁]; split_ifs <;> norm_num [gramScale]
    refine ⟨c₁ * c', internalStepOrth g i k * U', mul_pos hc₁_pos hc',
      Subgroup.mul_mem _ (internalStepOrth_mem_gadgetSubgroup g i k) hU', ?_⟩
    have hstep := internal_crossGram_reindex g T hi hk
    have hmul_re :
        Matrix.reindex (internalBlockEquiv s i hi) (internalBlockEquiv s j hj)
            (crossGram g T i k * chainCrossMat g T k rest j) =
          Matrix.reindex (internalBlockEquiv s i hi) (internalBlockEquiv s k hk)
              (crossGram g T i k) *
            Matrix.reindex (internalBlockEquiv s k hk) (internalBlockEquiv s j hj)
              (chainCrossMat g T k rest j) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    change Matrix.reindex (internalBlockEquiv s i hi) (internalBlockEquiv s j hj)
        (crossGram g T i k * chainCrossMat g T k rest j) = _
    rw [hmul_re, hstep, htail, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl

lemma endpoint_crossGram_to_internal {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {k : Fin 6} (hk : isEndpoint6 k = false) :
    (crossGram g T 0 k).submatrix id (internalBlockEquiv s k hk).symm =
      gramScale • rowMat (uVec s) ∧
    (crossGram g T 5 k).submatrix id (internalBlockEquiv s k hk).symm =
      gramScale • rowMat (vVec s T) ∧
    (crossGram g T k 0).submatrix (internalBlockEquiv s k hk).symm id =
      gramScale • colMat (uVec s) ∧
    (crossGram g T k 5).submatrix (internalBlockEquiv s k hk).symm id =
      gramScale • colMat (vVec s T) := by
  have hmain : ∀ (a : Fin 6) (ha : isEndpoint6 a = false),
      (crossGram g T 0 a).submatrix id (internalBlockEquiv s a ha).symm =
        gramScale • rowMat (uVec s) ∧
      (crossGram g T 5 a).submatrix id (internalBlockEquiv s a ha).symm =
        gramScale • rowMat (vVec s T) ∧
      (crossGram g T a 0).submatrix (internalBlockEquiv s a ha).symm id =
        gramScale • colMat (uVec s) ∧
      (crossGram g T a 5).submatrix (internalBlockEquiv s a ha).symm id =
        gramScale • colMat (vVec s T) := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro ha
    all_goals try (exfalso; simp [isEndpoint6] at ha; done)
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  exact hmain k hk

lemma rowMat_mul_orth_mul_colMat {s : ℕ} (w₁ w₂ : SlotIdx s → ℝ) (U : OrthMat (SlotIdx s)) :
    (rowMat w₁ * U.mat * colMat w₂) 0 0 = w₁ ⬝ᵥ (U.mat *ᵥ w₂) := by
  simp only [Matrix.mul_apply, rowMat, colMat, Matrix.of_apply, dotProduct, mulVec]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Non-vanishing across a 1-dimensional endpoint bottleneck `e ∈ {0, 5}` (`BlockSpace s e = Fin 1`):
    for ANY non-zero matrices `X : Matrix α (BlockSpace s e) ℝ` and `Y : Matrix (BlockSpace s e) β ℝ`,
    their product `X * Y` is strictly non-zero! -/
lemma mul_ne_zero_across_endpoint {s : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    {e : Fin 6} (he : isEndpoint6 e = true)
    {X : Matrix α (BlockSpace s e) ℝ} {Y : Matrix (BlockSpace s e) β ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    X * Y ≠ 0 := by
  have hfin1 : ∀ {X' : Matrix α (Fin 1) ℝ} {Y' : Matrix (Fin 1) β ℝ},
      X' ≠ 0 → Y' ≠ 0 → X' * Y' ≠ 0 := by
    intro X' Y' hX' hY' h0
    have ⟨a₀, b₀, ha₀⟩ : ∃ a₀ : α, ∃ t : Fin 1, X' a₀ t ≠ 0 := by
      by_contra hall; push Not at hall; exact hX' (Matrix.ext hall)
    have ⟨t₁, c₀, hc₀⟩ : ∃ t : Fin 1, ∃ c₀ : β, Y' t c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hY' (Matrix.ext hall)
    have hb0 : b₀ = 0 := Subsingleton.elim _ _
    have ht0 : t₁ = 0 := Subsingleton.elim _ _
    subst hb0; subst ht0
    have hent := congrFun (congrFun h0 a₀) c₀
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.zero_apply] at hent
    exact mul_ne_zero ha₀ hc₀ hent
  have hmain : ∀ (a : Fin 6), isEndpoint6 a = true →
      ∀ (X' : Matrix α (BlockSpace s a) ℝ) (Y' : Matrix (BlockSpace s a) β ℝ),
        X' ≠ 0 → Y' ≠ 0 → X' * Y' ≠ 0 := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro ha X' Y' hX' hY'
    all_goals try (exfalso; simp [isEndpoint6] at ha; done)
    · exact hfin1 hX' hY'
    · exact hfin1 hX' hY'
  exact hmain e he X Y hX hY

lemma gadgetSubgroup_inr_entry {s : ℕ} {g : Fin s → SOGroup 6 ℝ}
    {U : OrthMat (SlotIdx s)} (hU : U ∈ gadgetSubgroup g) (a : Fin 2) (p : SlotIdx s) :
    U.mat p (Sum.inr a) = (if p = Sum.inr a then 1 else 0) ∧
    U.mat (Sum.inr a) p = (if p = Sum.inr a then 1 else 0) := by
  obtain ⟨σ, M, _, rfl⟩ := mem_gadgetSubgroup_decomp g hU
  rcases p with ⟨j, r, c⟩ | b
  · simp [slotOp, slotOpMat]
  · by_cases hba : b = a
    · subst hba; simp [slotOp, slotOpMat]
    · have hab : a ≠ b := Ne.symm hba
      simp [slotOp, slotOpMat, hba, hab]

lemma dot_vVec_orth_uVec_eq {s : ℕ} (T : SOGroup 6 ℝ) (U : OrthMat (SlotIdx s)) :
    vVec s T ⬝ᵥ (U.mat *ᵥ uVec s) = uVec s ⬝ᵥ ((U⁻¹).mat *ᵥ vVec s T) := by
  simp only [OrthMat.mat_inv, dotProduct, mulVec]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun y _ => by ring

private lemma gramScale_row_orth_col_mat {s : ℕ}
    (w₁ w₂ : SlotIdx s → ℝ) (c : ℝ) (U : OrthMat (SlotIdx s)) :
    (gramScale • rowMat w₁) * ((c • U.mat) * (gramScale • colMat w₂)) =
      (gramScale ^ 2 * c) • (rowMat w₁ * U.mat * colMat w₂) := by
  rw [Matrix.mul_assoc (rowMat w₁) U.mat (colMat w₂)]
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Pointwise matrix sandwich identity across internal blocks `a, b ∈ {1, 2, 3, 4}`
    between endpoints `{0, 5}`, avoiding `implicit`-transparency `Matrix` rewriting. -/
private lemma endpoint_sandwich_of_reindex_eq {s : ℕ}
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {a b : Fin 6} (ha : isEndpoint6 a = false) (hb : isEndpoint6 b = false)
    {mid : List (Fin 6)} {c : ℝ} {U : OrthMat (SlotIdx s)}
    (hf : Matrix.reindex (internalBlockEquiv s a ha) (internalBlockEquiv s b hb)
      (chainCrossMat g T a mid b) = c • U.mat) :
    crossGram g T 0 a * (chainCrossMat g T a mid b * crossGram g T b 0) =
      (gramScale • rowMat (uVec s)) * ((c • U.mat) * (gramScale • colMat (uVec s))) ∧
    crossGram g T 0 a * (chainCrossMat g T a mid b * crossGram g T b 5) =
      (gramScale • rowMat (uVec s)) * ((c • U.mat) * (gramScale • colMat (vVec s T))) ∧
    crossGram g T 5 a * (chainCrossMat g T a mid b * crossGram g T b 0) =
      (gramScale • rowMat (vVec s T)) * ((c • U.mat) * (gramScale • colMat (uVec s))) ∧
    crossGram g T 5 a * (chainCrossMat g T a mid b * crossGram g T b 5) =
      (gramScale • rowMat (vVec s T)) * ((c • U.mat) * (gramScale • colMat (vVec s T))) := by
  have hmain : ∀ (a' b' : Fin 6) (ha' : isEndpoint6 a' = false) (hb' : isEndpoint6 b' = false),
      Matrix.reindex (internalBlockEquiv s a' ha') (internalBlockEquiv s b' hb')
        (chainCrossMat g T a' mid b') = c • U.mat →
      crossGram g T 0 a' * (chainCrossMat g T a' mid b' * crossGram g T b' 0) =
        (gramScale • rowMat (uVec s)) * ((c • U.mat) * (gramScale • colMat (uVec s))) ∧
      crossGram g T 0 a' * (chainCrossMat g T a' mid b' * crossGram g T b' 5) =
        (gramScale • rowMat (uVec s)) * ((c • U.mat) * (gramScale • colMat (vVec s T))) ∧
      crossGram g T 5 a' * (chainCrossMat g T a' mid b' * crossGram g T b' 0) =
        (gramScale • rowMat (vVec s T)) * ((c • U.mat) * (gramScale • colMat (uVec s))) ∧
      crossGram g T 5 a' * (chainCrossMat g T a' mid b' * crossGram g T b' 5) =
        (gramScale • rowMat (vVec s T)) * ((c • U.mat) * (gramScale • colMat (vVec s T))) := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro ha' hb' hf'
    all_goals try (exfalso; simp [isEndpoint6] at ha'; done)
    all_goals try (exfalso; simp [isEndpoint6] at hb'; done)
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r t; dsimp only [Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) (Finset.sum_congr rfl fun y _ =>
            congrArg (· * _) (congrFun (congrFun hf' x) y))
      · ext r t; dsimp only [Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) (Finset.sum_congr rfl fun y _ =>
            congrArg (· * _) (congrFun (congrFun hf' x) y))
      · ext r t; dsimp only [Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) (Finset.sum_congr rfl fun y _ =>
            congrArg (· * _) (congrFun (congrFun hf' x) y))
      · ext r t; dsimp only [Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) (Finset.sum_congr rfl fun y _ =>
            congrArg (· * _) (congrFun (congrFun hf' x) y))
  exact hmain a b ha hb hf

/-- Pointwise half-endpoint matrix multiplication identity for internal blocks `a, b ∈ {1, 2, 3, 4}`. -/
private lemma half_endpoint_of_reindex_eq {s : ℕ}
    (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {a b : Fin 6} (ha : isEndpoint6 a = false) (hb : isEndpoint6 b = false)
    {mid : List (Fin 6)} {c : ℝ} {U : OrthMat (SlotIdx s)}
    (hf : Matrix.reindex (internalBlockEquiv s a ha) (internalBlockEquiv s b hb)
      (chainCrossMat g T a mid b) = c • U.mat) :
    Matrix.reindex (internalBlockEquiv s a ha) (Equiv.refl (Fin 1))
      (chainCrossMat g T a mid b * crossGram g T b 0) =
      (c • U.mat) * (gramScale • colMat (uVec s)) ∧
    Matrix.reindex (internalBlockEquiv s a ha) (Equiv.refl (Fin 1))
      (chainCrossMat g T a mid b * crossGram g T b 5) =
      (c • U.mat) * (gramScale • colMat (vVec s T)) ∧
    Matrix.reindex (Equiv.refl (Fin 1)) (internalBlockEquiv s b hb)
      (crossGram g T 0 a * chainCrossMat g T a mid b) =
      (gramScale • rowMat (uVec s)) * (c • U.mat) ∧
    Matrix.reindex (Equiv.refl (Fin 1)) (internalBlockEquiv s b hb)
      (crossGram g T 5 a * chainCrossMat g T a mid b) =
      (gramScale • rowMat (vVec s T)) * (c • U.mat) := by
  have hmain : ∀ (a' b' : Fin 6) (ha' : isEndpoint6 a' = false) (hb' : isEndpoint6 b' = false),
      Matrix.reindex (internalBlockEquiv s a' ha') (internalBlockEquiv s b' hb')
        (chainCrossMat g T a' mid b') = c • U.mat →
      Matrix.reindex (internalBlockEquiv s a' ha') (Equiv.refl (Fin 1))
        (chainCrossMat g T a' mid b' * crossGram g T b' 0) =
        (c • U.mat) * (gramScale • colMat (uVec s)) ∧
      Matrix.reindex (internalBlockEquiv s a' ha') (Equiv.refl (Fin 1))
        (chainCrossMat g T a' mid b' * crossGram g T b' 5) =
        (c • U.mat) * (gramScale • colMat (vVec s T)) ∧
      Matrix.reindex (Equiv.refl (Fin 1)) (internalBlockEquiv s b' hb')
        (crossGram g T 0 a' * chainCrossMat g T a' mid b') =
        (gramScale • rowMat (uVec s)) * (c • U.mat) ∧
      Matrix.reindex (Equiv.refl (Fin 1)) (internalBlockEquiv s b' hb')
        (crossGram g T 5 a' * chainCrossMat g T a' mid b') =
        (gramScale • rowMat (vVec s T)) * (c • U.mat) := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro ha' hb' hf'
    all_goals try (exfalso; simp [isEndpoint6] at ha'; done)
    all_goals try (exfalso; simp [isEndpoint6] at hb'; done)
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r t
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, internalBlockEquiv,
          Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (· * _) (congrFun (congrFun hf' r) x)
      · ext r t
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, internalBlockEquiv,
          Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (· * _) (congrFun (congrFun hf' r) x)
      · ext r t
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, internalBlockEquiv,
          Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) (congrFun (congrFun hf' x) t)
      · ext r t
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, internalBlockEquiv,
          Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.mul_apply, crossGram]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) (congrFun (congrFun hf' x) t)
  exact hmain a b ha hb hf

/-- Unified formula for any endpoint-to-endpoint chain `e₁ → mid → e₂` (`e₁, e₂ ∈ {0, 5}`)
    whose non-empty intermediate list `mid ≠ []` is purely internal (`∀ k ∈ mid, isEndpoint6 k = false`):
    there exist `C > 0` and `U ∈ gadgetSubgroup g` such that `(chainCrossMat g T e₁ mid e₂) 0 0`
    equals `C * (w_{e₁} ⬝ᵥ (U.mat *ᵥ w_{e₂}))`. -/
lemma endpoint_to_endpoint_internal_chain {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {mid : List (Fin 6)} (hmid_ne : mid ≠ []) (hmid : ∀ k ∈ mid, isEndpoint6 k = false) :
    ∃ (C : ℝ) (U : OrthMat (SlotIdx s)),
      0 < C ∧ U ∈ gadgetSubgroup g ∧
      (chainCrossMat g T 0 mid 0) (0 : Fin 1) (0 : Fin 1) = C * (uVec s ⬝ᵥ (U.mat *ᵥ uVec s)) ∧
      (chainCrossMat g T 0 mid 5) (0 : Fin 1) (0 : Fin 1) = C * (uVec s ⬝ᵥ (U.mat *ᵥ vVec s T)) ∧
      (chainCrossMat g T 5 mid 0) (0 : Fin 1) (0 : Fin 1) = C * (vVec s T ⬝ᵥ (U.mat *ᵥ uVec s)) ∧
      (chainCrossMat g T 5 mid 5) (0 : Fin 1) (0 : Fin 1) = C * (vVec s T ⬝ᵥ (U.mat *ᵥ vVec s T)) := by
  cases mid with
  | nil => exact False.elim (hmid_ne rfl)
  | cons k₁ rest =>
    have hk₁ : isEndpoint6 k₁ = false := hmid k₁ List.mem_cons_self
    cases hrest_eq : rest with
    | nil =>
      refine ⟨gramScale ^ 2, 1, sq_pos_of_pos gramScale_pos, Subgroup.one_mem _, ?_, ?_, ?_, ?_⟩
      · have h1 : ∀ (a : Fin 6), isEndpoint6 a = false →
            chainCrossMat g T 0 [a] 0 =
              (gramScale • rowMat (uVec s)) * (gramScale • colMat (uVec s)) := by
          refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro ha
          all_goals try (exfalso; simp [isEndpoint6] at ha; done)
          all_goals rfl
        have hdot := rowMat_mul_orth_mul_colMat (uVec s) (uVec s) (1 : OrthMat (SlotIdx s))
        rw [OrthMat.mat_one, Matrix.mul_one] at hdot
        rw [h1 k₁ hk₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, hdot]
        simp [sq, Matrix.one_mulVec]
      · have h1 : ∀ (a : Fin 6), isEndpoint6 a = false →
            chainCrossMat g T 0 [a] 5 =
              (gramScale • rowMat (uVec s)) * (gramScale • colMat (vVec s T)) := by
          refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro ha
          all_goals try (exfalso; simp [isEndpoint6] at ha; done)
          all_goals rfl
        have hdot := rowMat_mul_orth_mul_colMat (uVec s) (vVec s T) (1 : OrthMat (SlotIdx s))
        rw [OrthMat.mat_one, Matrix.mul_one] at hdot
        rw [h1 k₁ hk₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, hdot]
        simp [sq, Matrix.one_mulVec]
      · have h1 : ∀ (a : Fin 6), isEndpoint6 a = false →
            chainCrossMat g T 5 [a] 0 =
              (gramScale • rowMat (vVec s T)) * (gramScale • colMat (uVec s)) := by
          refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro ha
          all_goals try (exfalso; simp [isEndpoint6] at ha; done)
          all_goals rfl
        have hdot := rowMat_mul_orth_mul_colMat (vVec s T) (uVec s) (1 : OrthMat (SlotIdx s))
        rw [OrthMat.mat_one, Matrix.mul_one] at hdot
        rw [h1 k₁ hk₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, hdot]
        simp [sq, Matrix.one_mulVec]
      · have h1 : ∀ (a : Fin 6), isEndpoint6 a = false →
            chainCrossMat g T 5 [a] 5 =
              (gramScale • rowMat (vVec s T)) * (gramScale • colMat (vVec s T)) := by
          refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro ha
          all_goals try (exfalso; simp [isEndpoint6] at ha; done)
          all_goals rfl
        have hdot := rowMat_mul_orth_mul_colMat (vVec s T) (vVec s T) (1 : OrthMat (SlotIdx s))
        rw [OrthMat.mat_one, Matrix.mul_one] at hdot
        rw [h1 k₁ hk₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, hdot]
        simp [sq, Matrix.one_mulVec]
    | cons r₀ rs =>
      have hrest_ne : rest ≠ [] := by rw [hrest_eq]; exact List.cons_ne_nil r₀ rs
      let m_inner := rest.dropLast
      let k₂ := rest.getLast hrest_ne
      have hsplit : rest = m_inner ++ [k₂] := (List.dropLast_append_getLast hrest_ne).symm
      have hk₂_mem : k₂ ∈ k₁ :: rest := List.mem_cons_of_mem _ (List.getLast_mem hrest_ne)
      have hk₂ : isEndpoint6 k₂ = false := hmid k₂ hk₂_mem
      have hm_inner : ∀ k ∈ m_inner, isEndpoint6 k = false := by
        intro k hk
        have hsub : k ∈ rest := List.dropLast_subset rest hk
        exact hmid k (List.mem_cons_of_mem _ hsub)
      obtain ⟨c, U, hc, hU, hform⟩ :=
        internal_chainCrossMat_eq_smul_orth g T m_inner hm_inner hk₁ hk₂
      obtain ⟨hs00, hs05, hs50, hs55⟩ := endpoint_sandwich_of_reindex_eq g T hk₁ hk₂ hform
      refine ⟨gramScale ^ 2 * c, U, mul_pos (sq_pos_of_pos gramScale_pos) hc, hU, ?_, ?_, ?_, ?_⟩
      · rw [← hrest_eq, hsplit]
        change (crossGram g T 0 k₁ * chainCrossMat g T k₁ (m_inner ++ [k₂]) 0) (0 : Fin 1) (0 : Fin 1) = _
        rw [chainCrossMat_append g T m_inner k₁ k₂ 0 []]
        have hmat : crossGram g T 0 k₁ * (chainCrossMat g T k₁ m_inner k₂ * crossGram g T k₂ 0) =
            (gramScale ^ 2 * c) • (rowMat (uVec s) * U.mat * colMat (uVec s)) :=
          hs00.trans (gramScale_row_orth_col_mat _ _ _ _)
        have hent := congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
        rw [Matrix.smul_apply, rowMat_mul_orth_mul_colMat, smul_eq_mul] at hent
        exact hent
      · rw [← hrest_eq, hsplit]
        change (crossGram g T 0 k₁ * chainCrossMat g T k₁ (m_inner ++ [k₂]) 5) (0 : Fin 1) (0 : Fin 1) = _
        rw [chainCrossMat_append g T m_inner k₁ k₂ 5 []]
        have hmat : crossGram g T 0 k₁ * (chainCrossMat g T k₁ m_inner k₂ * crossGram g T k₂ 5) =
            (gramScale ^ 2 * c) • (rowMat (uVec s) * U.mat * colMat (vVec s T)) :=
          hs05.trans (gramScale_row_orth_col_mat _ _ _ _)
        have hent := congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
        rw [Matrix.smul_apply, rowMat_mul_orth_mul_colMat, smul_eq_mul] at hent
        exact hent
      · rw [← hrest_eq, hsplit]
        change (crossGram g T 5 k₁ * chainCrossMat g T k₁ (m_inner ++ [k₂]) 0) (0 : Fin 1) (0 : Fin 1) = _
        rw [chainCrossMat_append g T m_inner k₁ k₂ 0 []]
        have hmat : crossGram g T 5 k₁ * (chainCrossMat g T k₁ m_inner k₂ * crossGram g T k₂ 0) =
            (gramScale ^ 2 * c) • (rowMat (vVec s T) * U.mat * colMat (uVec s)) :=
          hs50.trans (gramScale_row_orth_col_mat _ _ _ _)
        have hent := congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
        rw [Matrix.smul_apply, rowMat_mul_orth_mul_colMat, smul_eq_mul] at hent
        exact hent
      · rw [← hrest_eq, hsplit]
        change (crossGram g T 5 k₁ * chainCrossMat g T k₁ (m_inner ++ [k₂]) 5) (0 : Fin 1) (0 : Fin 1) = _
        rw [chainCrossMat_append g T m_inner k₁ k₂ 5 []]
        have hmat : crossGram g T 5 k₁ * (chainCrossMat g T k₁ m_inner k₂ * crossGram g T k₂ 5) =
            (gramScale ^ 2 * c) • (rowMat (vVec s T) * U.mat * colMat (vVec s T)) :=
          hs55.trans (gramScale_row_orth_col_mat _ _ _ _)
        have hent := congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
        rw [Matrix.smul_apply, rowMat_mul_orth_mul_colMat, smul_eq_mul] at hent
        exact hent

/-- Base segment non-vanishing when `T ∉ H`: if `mid` contains NO endpoints `{0, 5}`, then
    `chainCrossMat g T i mid j ≠ 0` for all `i, j : Fin 6`. -/
lemma chainCrossMat_ne_zero_of_no_internal_endpoints {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) {T : SOGroup 6 ℝ}
    (hT_not : T ∉ Subgroup.closure (Set.range g))
    {mid : List (Fin 6)} (hmid : ∀ k ∈ mid, isEndpoint6 k = false)
    (i j : Fin 6) :
    chainCrossMat g T i mid j ≠ 0 := by
  obtain ⟨hiff_zero, hbounds⟩ := slot_frobenius_zero_amplitude_iff hs g T
  have hno_zero : ∀ U ∈ gadgetSubgroup g, uVec s ⬝ᵥ (U.mat *ᵥ vVec s T) ≠ 0 :=
    fun U hU h0 => hT_not (hiff_zero.mp ⟨U, hU, h0⟩)
  cases hmid_eq : mid with
  | nil =>
    obtain ⟨x₀, y₀, hxy₀⟩ := crossGram_exists_nonzero_entry g T i j
    intro h0
    exact hxy₀ (congrFun (congrFun h0 x₀) y₀)
  | cons k₁ rest =>
    rw [← hmid_eq]
    have hmid_ne : mid ≠ [] := by rw [hmid_eq]; exact List.cons_ne_nil k₁ rest
    by_cases hi : isEndpoint6 i = false
    · by_cases hj : isEndpoint6 j = false
      · -- Internal `i` to internal `j`
        obtain ⟨c, U, hc, hU, hform⟩ :=
          internal_chainCrossMat_eq_smul_orth g T mid hmid hi hj
        intro h0
        rw [h0] at hform
        have hent := congrFun (congrFun hform (Sum.inr 0)) (Sum.inr 0)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply,
          Matrix.smul_apply, smul_eq_mul, (gadgetSubgroup_inr_entry hU 0 (Sum.inr 0)).1,
          ↓reduceIte, mul_one] at hent
        linarith only [hc, hent]
      · -- Internal `i` to endpoint `j ∈ {0, 5}`
        have hj_ep : j = 0 ∨ j = 5 := by
          fin_cases j <;> simp [isEndpoint6] at hj ⊢
        let m_pre := mid.dropLast
        let k₂ := mid.getLast hmid_ne
        have hsplit : mid = m_pre ++ [k₂] := (List.dropLast_append_getLast hmid_ne).symm
        have hk₂ : isEndpoint6 k₂ = false := hmid k₂ (List.getLast_mem hmid_ne)
        have hm_pre : ∀ k ∈ m_pre, isEndpoint6 k = false :=
          fun k hk => hmid k (List.dropLast_subset mid hk)
        obtain ⟨c, U, hc, hU, hform⟩ :=
          internal_chainCrossMat_eq_smul_orth g T m_pre hm_pre hi hk₂
        rw [hsplit, chainCrossMat_append g T m_pre i k₂ j []]
        change chainCrossMat g T i m_pre k₂ * crossGram g T k₂ j ≠ 0
        intro h0
        rcases hj_ep with rfl | rfl
        · have hmat := (half_endpoint_of_reindex_eq g T hi hk₂ hform).1
          rw [h0] at hmat
          have hval := congrFun (congrFun hmat (Sum.inr 0)) (0 : Fin 1)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply,
            Matrix.smul_apply, Matrix.mul_apply, colMat, Matrix.of_apply, smul_eq_mul] at hval
          rw [Finset.sum_eq_single (Sum.inr 0)] at hval
          · simp only [(gadgetSubgroup_inr_entry hU 0 (Sum.inr 0)).2, ↓reduceIte,
              uVec] at hval
            have hpos : 0 < c * gramScale * 3 := by
              have hz := gramScale_pos; positivity
            linarith only [hval, hpos]
          · intro x _ hx
            rw [(gadgetSubgroup_inr_entry hU 0 x).2]; simp [hx]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have hmat := (half_endpoint_of_reindex_eq g T hi hk₂ hform).2.1
          rw [h0] at hmat
          have hval := congrFun (congrFun hmat (Sum.inr 1)) (0 : Fin 1)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply,
            Matrix.smul_apply, Matrix.mul_apply, colMat, Matrix.of_apply, smul_eq_mul] at hval
          rw [Finset.sum_eq_single (Sum.inr 1)] at hval
          · simp only [(gadgetSubgroup_inr_entry hU 1 (Sum.inr 1)).2, ↓reduceIte,
              vVec] at hval
            have hpos : 0 < c * gramScale * 3 := by
              have hz := gramScale_pos; positivity
            linarith only [hval, hpos]
          · intro x _ hx
            rw [(gadgetSubgroup_inr_entry hU 1 x).2]; simp [hx]
          · intro h; exact False.elim (h (Finset.mem_univ _))
    · by_cases hj : isEndpoint6 j = false
      · -- Endpoint `i ∈ {0, 5}` to internal `j`
        have hi_ep : i = 0 ∨ i = 5 := by
          fin_cases i <;> simp [isEndpoint6] at hi ⊢
        have hk₁ : isEndpoint6 k₁ = false := hmid k₁ (by rw [hmid_eq]; exact List.mem_cons_self)
        have hrest : ∀ k ∈ rest, isEndpoint6 k = false :=
          fun k hk => hmid k (by rw [hmid_eq]; exact List.mem_cons_of_mem _ hk)
        obtain ⟨c, U, hc, hU, hform⟩ :=
          internal_chainCrossMat_eq_smul_orth g T rest hrest hk₁ hj
        rw [hmid_eq]
        change crossGram g T i k₁ * chainCrossMat g T k₁ rest j ≠ 0
        intro h0
        rcases hi_ep with rfl | rfl
        · have hmat := (half_endpoint_of_reindex_eq g T hk₁ hj hform).2.2.1
          rw [h0] at hmat
          have hval := congrFun (congrFun hmat (0 : Fin 1)) (Sum.inr 0)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply,
            Matrix.smul_apply, Matrix.mul_apply, rowMat, Matrix.of_apply, smul_eq_mul] at hval
          rw [Finset.sum_eq_single (Sum.inr 0)] at hval
          · simp only [(gadgetSubgroup_inr_entry hU 0 (Sum.inr 0)).1, ↓reduceIte,
              uVec, mul_one] at hval
            have hpos : 0 < gramScale * c * 3 := by
              have hz := gramScale_pos; positivity
            linarith only [hval, hpos]
          · intro x _ hx
            rw [(gadgetSubgroup_inr_entry hU 0 x).1]; simp [hx]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have hmat := (half_endpoint_of_reindex_eq g T hk₁ hj hform).2.2.2
          rw [h0] at hmat
          have hval := congrFun (congrFun hmat (0 : Fin 1)) (Sum.inr 1)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply,
            Matrix.smul_apply, Matrix.mul_apply, rowMat, Matrix.of_apply, smul_eq_mul] at hval
          rw [Finset.sum_eq_single (Sum.inr 1)] at hval
          · simp only [(gadgetSubgroup_inr_entry hU 1 (Sum.inr 1)).1, ↓reduceIte,
              vVec, mul_one] at hval
            have hpos : 0 < gramScale * c * 3 := by
              have hz := gramScale_pos; positivity
            linarith only [hval, hpos]
          · intro x _ hx
            rw [(gadgetSubgroup_inr_entry hU 1 x).1]; simp [hx]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      · -- Endpoint `i ∈ {0, 5}` to endpoint `j ∈ {0, 5}`
        have hi_ep : i = 0 ∨ i = 5 := by fin_cases i <;> simp [isEndpoint6] at hi ⊢
        have hj_ep : j = 0 ∨ j = 5 := by fin_cases j <;> simp [isEndpoint6] at hj ⊢
        obtain ⟨C, U, hC, hU, h00, h05, h50, h55⟩ :=
          endpoint_to_endpoint_internal_chain g T hmid_ne hmid
        intro h0
        rcases hi_ep with rfl | rfl <;> rcases hj_ep with rfl | rfl
        · have hent := congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1)
          simp only [Matrix.zero_apply] at hent
          rw [h00] at hent
          have hge3 := (hbounds U hU).2.1
          have hpos : 0 < C * (uVec s ⬝ᵥ (U.mat *ᵥ uVec s)) :=
            mul_pos hC (lt_of_lt_of_le (by norm_num) hge3)
          linarith only [hent, hpos]
        · have hent := congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1)
          simp only [Matrix.zero_apply] at hent
          rw [h05] at hent
          exact mul_ne_zero (ne_of_gt hC) (hno_zero U hU) hent
        · have hent := congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1)
          simp only [Matrix.zero_apply] at hent
          rw [h50, dot_vVec_orth_uVec_eq] at hent
          exact mul_ne_zero (ne_of_gt hC) (hno_zero U⁻¹ (Subgroup.inv_mem _ hU)) hent
        · have hent := congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1)
          simp only [Matrix.zero_apply] at hent
          rw [h55] at hent
          have hge7 := (hbounds U hU).2.2
          have hpos : 0 < C * (vVec s T ⬝ᵥ (U.mat *ᵥ vVec s T)) :=
            mul_pos hC (lt_of_lt_of_le (by norm_num) hge7)
          linarith only [hent, hpos]

/-- Splitting a list at its first element satisfying `isEndpoint6 = true` (if any). -/
private lemma split_first_endpoint :
    ∀ (L : List (Fin 6)),
      (∀ k ∈ L, isEndpoint6 k = false) ∨
      ∃ (pre : List (Fin 6)) (e : Fin 6) (post : List (Fin 6)),
        isEndpoint6 e = true ∧ (∀ k ∈ pre, isEndpoint6 k = false) ∧
        L = pre ++ e :: post
  | [] => Or.inl (fun _ h => False.elim (List.not_mem_nil h))
  | x :: xs => by
    cases hx : isEndpoint6 x
    · rcases split_first_endpoint xs with hall | ⟨pre, e, post, he, hpre, rfl⟩
      · left
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hxs
        · exact hx
        · exact hall k hxs
      · right
        refine ⟨x :: pre, e, post, he, ?_, rfl⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hp
        · exact hx
        · exact hpre k hp
    · right
      exact ⟨[], x, xs, hx, fun _ h => False.elim (List.not_mem_nil h), rfl⟩

/-- **Theorem 3c (`T ∉ H` Universal Word Non-Vanishing)**:
    Whenever `T ∉ Subgroup.closure (Set.range g)`, EVERY finite label word `w : List (Fin 6)`
    has strictly non-zero matrix product `matWordProd (sixBlockExp hs g T) w ≠ 0`. -/
theorem matWordProd_sixBlockExp_ne_zero_of_notMem {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) {T : SOGroup 6 ℝ}
    (hT_not : T ∉ Subgroup.closure (Set.range g))
    (w : List (Fin 6)) :
    matWordProd (sixBlockExp hs g T) w ≠ 0 := by
  have hchain_all : ∀ (n : ℕ) (mid : List (Fin 6)),
      mid.length ≤ n → ∀ (i j : Fin 6), chainCrossMat g T i mid j ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro mid hlen i j
      have hnil : mid = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      exact chainCrossMat_ne_zero_of_no_internal_endpoints hs g hT_not
        (fun _ h => False.elim (List.not_mem_nil h)) i j
    | succ n ih =>
      intro mid hlen i j
      rcases split_first_endpoint mid with hall | ⟨pre, e, post, he, hpre, hEq⟩
      · exact chainCrossMat_ne_zero_of_no_internal_endpoints hs g hT_not hall i j
      · rw [hEq, chainCrossMat_append g T pre i e j post]
        have hpost_len : post.length ≤ n := by
          have h1 := congrArg List.length hEq
          simp at h1; omega
        exact mul_ne_zero_across_endpoint he
          (chainCrossMat_ne_zero_of_no_internal_endpoints hs g hT_not hpre i e)
          (ih post hpost_len e j)
  cases w with
  | nil =>
    rw [matWordProd_nil]
    exact one_matrix_ne_zero (by omega)
  | cons i rest =>
    cases rest with
    | nil => exact matWordProd_sixBlockExp_singleton_ne_zero hs g T i
    | cons r₀ rs =>
      have hne : r₀ :: rs ≠ [] := List.cons_ne_nil r₀ rs
      let mid := (r₀ :: rs).dropLast
      let j := (r₀ :: rs).getLast hne
      have hsplit : r₀ :: rs = mid ++ [j] := (List.dropLast_append_getLast hne).symm
      rw [hsplit, matWordProd_sixBlockExp_two_or_more_ne_zero_iff hs g T i j mid]
      exact hchain_all mid.length mid (le_refl _) i j

/-- Subset-restricted spanning word predicate (governing active hypothesis subsets). -/
def HasSubsetSpanningWord {h d : ℕ} (M : Experiment h d) (S : Finset (Fin h)) : Prop :=
  ∃ w : List (Fin h), (∀ i ∈ w, i ∈ S) ∧ (∀ i ∈ S, i ∈ w) ∧ matWordProd M w ≠ 0

/-- **`T ∉ H` Universal Indistinguishability Corollary**:
    When `T ∉ H`, for EVERY finite-dimensional auxiliary experiment `J`, `sixBlockExp hs g T ⊗ₑ J`
    and `trivialOneDimExp 6 ⊗ₑ J` have the exact same non-zero words, the exact same active subsets,
    and the exact same full-spanning status. -/
theorem sixBlockExp_indistinguishable_of_notMem {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) {T : SOGroup 6 ℝ}
    (hT_not : T ∉ Subgroup.closure (Set.range g))
    {d_J : ℕ} (J : Experiment 6 d_J) :
    (∀ w : List (Fin 6),
      matWordProd (sixBlockExp hs g T ⊗ₑ J) w ≠ 0 ↔
        matWordProd (trivialOneDimExp 6 ⊗ₑ J) w ≠ 0) ∧
    (∀ S : Finset (Fin 6),
      HasSubsetSpanningWord (sixBlockExp hs g T ⊗ₑ J) S ↔
        HasSubsetSpanningWord (trivialOneDimExp 6 ⊗ₑ J) S) ∧
    (HasSpanningWord (sixBlockExp hs g T ⊗ₑ J) ↔
      HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J)) := by
  have hword : ∀ w : List (Fin 6),
      matWordProd (sixBlockExp hs g T ⊗ₑ J) w ≠ 0 ↔
        matWordProd (trivialOneDimExp 6 ⊗ₑ J) w ≠ 0 := by
    intro w
    rw [matWordProd_expTensor, matWordProd_expTensor,
      matTensor_ne_zero_iff, matTensor_ne_zero_iff, matWordProd_trivialOneDimExp,
      and_iff_right (matWordProd_sixBlockExp_ne_zero_of_notMem hs g hT_not w),
      and_iff_right (one_matrix_ne_zero Nat.one_pos)]
  refine ⟨hword, fun S => ?_, ?_⟩
  · unfold HasSubsetSpanningWord
    exact exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => hword w
  · unfold HasSpanningWord
    exact exists_congr fun w => and_congr_right fun _ => hword w

/-! ### Direction 2 (`T ∈ H`): Straight-Line Path Auxiliary Experiment `J` & Telescoping Elimination -/

/-- Signed generator evaluation in `<A, B>` (`false ↦ A^{±1}, true ↦ B^{±1}`). -/
def evalSignedGadgetGen {s : ℕ} (g : Fin s → SOGroup 6 ℝ) :
    Bool × Bool → OrthMat (SlotIdx s)
  | (false, true) => slotShiftOrth s
  | (false, false) => (slotShiftOrth s)⁻¹
  | (true, true) => slotMultOrth g
  | (true, false) => (slotMultOrth g)⁻¹

lemma exists_signed_word_of_mem_gadgetSubgroup {s : ℕ} (g : Fin s → SOGroup 6 ℝ)
    {U : OrthMat (SlotIdx s)} (hU : U ∈ gadgetSubgroup g) :
    ∃ gens : List (Bool × Bool), (gens.map (evalSignedGadgetGen g)).prod = U := by
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨[(false, true)], by simp [evalSignedGadgetGen]⟩
    · exact ⟨[(true, true)], by simp [evalSignedGadgetGen]⟩
  | one =>
    exact ⟨[], rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g₁, rfl⟩
    rcases ih₂ with ⟨g₂, rfl⟩
    exact ⟨g₁ ++ g₂, by simp [List.map_append, List.prod_append]⟩
  | inv _ _ ih =>
    rcases ih with ⟨gs, rfl⟩
    have hrev : ∀ L : List (Bool × Bool),
        ((L.reverse.map (fun p => (p.1, !p.2))).map (evalSignedGadgetGen g)).prod =
          ((L.map (evalSignedGadgetGen g)).prod)⁻¹ := by
      intro L
      induction L with
      | nil => simp
      | cons p L' ihL =>
        simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, _root_.mul_inv_rev, ihL]
        congr 1
        rcases p with ⟨a, b⟩
        cases a <;> cases b <;> simp [evalSignedGadgetGen]
    exact ⟨gs.reverse.map (fun p => (p.1, !p.2)), hrev gs⟩

/-- 3-step internal label loop realizing each signed generator after `1`:
    `(false, true) ↦ [2, 3, 1]` (`A`), `(false, false) ↦ [3, 2, 1]` (`A⁻¹`),
    `(true, true) ↦ [3, 4, 1]` (`B`), `(true, false) ↦ [4, 3, 1]` (`B⁻¹`). -/
def genLoop6 : Bool × Bool → List (Fin 6)
  | (false, true) => [2, 3, 1]
  | (false, false) => [3, 2, 1]
  | (true, true) => [3, 4, 1]
  | (true, false) => [4, 3, 1]

/-- Internal color sequence `1 :: (loops ++ [2, 1, 3, 1, 4, 1])` visiting `{1, 2, 3, 4}` with
    no adjacent equal labels and total step product equal to `(gens.map evalSignedGadgetGen).prod`. -/
def internalPathList6 (gens : List (Bool × Bool)) : List (Fin 6) :=
  1 :: ((gens.map genLoop6).flatten ++ [2, 1, 3, 1, 4, 1])

/-- Full 6-hypothesis straight-line path coloring `[0] ++ internalPathList6 gens ++ [5]`. -/
def fullPathList6 (gens : List (Bool × Bool)) : List (Fin 6) :=
  (0 : Fin 6) :: (internalPathList6 gens ++ [5])

lemma internalPathList6_no_endpoints (gens : List (Bool × Bool)) :
    ∀ c ∈ internalPathList6 gens, isEndpoint6 c = false := by
  intro c hc
  simp only [internalPathList6, List.mem_cons, List.mem_append, List.mem_flatten] at hc
  rcases hc with rfl | ⟨l, hl, hcl⟩ | htail
  · rfl
  · rcases List.mem_map.mp hl with ⟨p, _, rfl⟩
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;>
      (simp only [genLoop6, List.mem_cons, List.not_mem_nil, or_false] at hcl;
       rcases hcl with rfl | rfl | rfl <;> rfl)
  · simp only [List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma internalPathList6_noAdjEq (gens : List (Bool × Bool)) :
    NoAdjEq (internalPathList6 gens) := by
  have hrec : ∀ gs : List (Bool × Bool),
      NoAdjEq (1 :: ((gs.map genLoop6).flatten ++ [2, 1, 3, 1, 4, 1])) := by
    intro gs
    induction gs with
    | nil => simp [NoAdjEq]
    | cons p gs' ih =>
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;>
        (simp only [List.map_cons, List.flatten_cons, genLoop6, List.cons_append, NoAdjEq];
         exact ⟨by decide, by decide, by decide, ih⟩)
  exact hrec gens

/-- Product of `internalStepOrth g` along a color sequence `cs`. -/
def listStepOrthProd {s : ℕ} (g : Fin s → SOGroup 6 ℝ) :
    List (Fin 6) → OrthMat (SlotIdx s)
  | [] => 1
  | [_] => 1
  | a :: b :: rest => internalStepOrth g a b * listStepOrthProd g (b :: rest)

lemma listStepOrthProd_internalPathList6 {s : ℕ} (g : Fin s → SOGroup 6 ℝ)
    (gens : List (Bool × Bool)) :
    listStepOrthProd g (internalPathList6 gens) =
      (gens.map (evalSignedGadgetGen g)).prod := by
  unfold internalPathList6
  induction gens with
  | nil =>
    simp [listStepOrthProd, internalStepOrth]
  | cons p gs ih =>
    simp only [List.map_cons, List.flatten_cons, List.prod_cons]
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;>
      simp [genLoop6, listStepOrthProd, internalStepOrth, evalSignedGadgetGen, ih]

/-- Cumulative right-multiplied orthogonal prefix `Φ(k)` along `cs : List (Fin 6)`:
    `Φ(0) = 1` and `Φ(k + 1) = Φ(k) * internalStepOrth g cs[k] cs[k + 1]`. -/
def prefixStepOrth {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (cs : List (Fin 6)) :
    ℕ → OrthMat (SlotIdx s)
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < cs.length then
      prefixStepOrth g cs k * internalStepOrth g (cs[k]'(by omega)) (cs[k + 1]'hk)
    else
      prefixStepOrth g cs k

lemma prefixStepOrth_last_eq_listStepOrthProd {s : ℕ} (g : Fin s → SOGroup 6 ℝ) :
    ∀ (cs : List (Fin 6)), 1 ≤ cs.length →
      prefixStepOrth g cs (cs.length - 1) = listStepOrthProd g cs := by
  have hgen : ∀ (cs : List (Fin 6)) (P : OrthMat (SlotIdx s)),
      1 ≤ cs.length →
      P * prefixStepOrth g cs (cs.length - 1) = P * listStepOrthProd g cs := by
    intro cs
    induction cs with
    | nil => intro _ h; simp at h
    | cons a rest ih =>
      intro P _
      cases rest with
      | nil => simp [prefixStepOrth, listStepOrthProd]
      | cons b rs =>
        have hdrop : ∀ k : ℕ, k < (b :: rs).length →
            prefixStepOrth g (a :: b :: rs) (k + 1) =
              internalStepOrth g a b * prefixStepOrth g (b :: rs) k := by
          intro k
          induction k with
          | zero =>
            intro _
            simp [prefixStepOrth]
          | succ k ihk =>
            intro hk_lt
            have hlt₁ : (k + 1) + 1 < (a :: b :: rs).length := by
              simp at hk_lt ⊢; omega
            calc prefixStepOrth g (a :: b :: rs) ((k + 1) + 1)
                = prefixStepOrth g (a :: b :: rs) (k + 1) *
                    internalStepOrth g ((b :: rs)[k]'(by omega)) ((b :: rs)[k + 1]'hk_lt) := by
                  rw [prefixStepOrth]
                  simp only [hlt₁, ↓reduceDIte]
                  rfl
              _ = internalStepOrth g a b * prefixStepOrth g (b :: rs) (k + 1) := by
                  rw [ihk (by omega), mul_assoc]
                  congr 1
                  rw [prefixStepOrth]
                  simp only [hk_lt, ↓reduceDIte]
        have hlen_sub : (a :: b :: rs).length - 1 = ((b :: rs).length - 1) + 1 := by simp
        have hsub_lt : (b :: rs).length - 1 < (b :: rs).length := by simp
        rw [hlen_sub, hdrop ((b :: rs).length - 1) hsub_lt, ← mul_assoc]
        rw [ih (P * internalStepOrth g a b) (by simp)]
        simp [listStepOrthProd, mul_assoc]
  intro cs hcs
  simpa using hgen cs 1 hcs

lemma noAdjEq_getElem_ne :
    ∀ {cs : List (Fin 6)}, NoAdjEq cs →
      ∀ (k : ℕ) (hk : k + 1 < cs.length), cs[k]'(by omega) ≠ cs[k + 1]'hk
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | a :: b :: rest, h, 0, _ => h.1
  | _ :: b :: rest, h, k + 1, hk =>
    noAdjEq_getElem_ne h.2 k (by simp at hk ⊢; omega)

/-- Single-step telescoping identity on `cs` (`NoAdjEq cs`, no endpoints):
    for any lazy-adjacent positions `p, q < cs.length` (`|p - q| ≤ 1`),
    reindexing `crossGram g T cs[p] cs[q]` yields
    `(if p = q then 1 else gramScale) • ((prefixStepOrth g cs p)⁻¹ * prefixStepOrth g cs q).mat`. -/
lemma internal_lazy_step_telescoping {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {cs : List (Fin 6)} (hno_ep : ∀ c ∈ cs, isEndpoint6 c = false) (hnoadj : NoAdjEq cs)
    {p q : ℕ} (hp : p < cs.length) (hq : q < cs.length)
    (hadj : p ≤ q + 1 ∧ q ≤ p + 1) :
    let hp_ep : isEndpoint6 (cs[p]'hp) = false := hno_ep _ (List.getElem_mem hp)
    let hq_ep : isEndpoint6 (cs[q]'hq) = false := hno_ep _ (List.getElem_mem hq)
    Matrix.reindex (internalBlockEquiv s (cs[p]'hp) hp_ep)
        (internalBlockEquiv s (cs[q]'hq) hq_ep)
        (crossGram g T (cs[p]'hp) (cs[q]'hq)) =
      (if p = q then (1 : ℝ) else gramScale) •
        ((prefixStepOrth g cs p)⁻¹ * prefixStepOrth g cs q).mat := by
  intro hp_ep hq_ep
  rw [internal_crossGram_reindex g T hp_ep hq_ep]
  have hcases : p = q ∨ q = p + 1 ∨ p = q + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [internalStepOrth_self]
  · have hne_c : cs[p]'hp ≠ cs[p + 1]'hq := noAdjEq_getElem_ne hnoadj p hq
    have hne_p : p ≠ p + 1 := by omega
    simp only [hne_c, hne_p, ↓reduceIte]
    congr 1
    have hpref : prefixStepOrth g cs (p + 1) =
        prefixStepOrth g cs p * internalStepOrth g (cs[p]'hp) (cs[p + 1]'hq) := by
      simp [prefixStepOrth, hq]
    rw [hpref, ← mul_assoc, inv_mul_cancel, one_mul]
  · have hne_c : cs[q + 1]'hp ≠ cs[q]'hq := (noAdjEq_getElem_ne hnoadj q hp).symm
    have hne_p : q + 1 ≠ q := by omega
    simp only [hne_c, hne_p, ↓reduceIte]
    congr 1
    have hpref : prefixStepOrth g cs (q + 1) =
        prefixStepOrth g cs q * internalStepOrth g (cs[q]'hq) (cs[q + 1]'hp) := by
      simp [prefixStepOrth, hp]
    rw [hpref, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, internalStepOrth_inv]

/-- Multi-step telescoping theorem along any lazy walk `ps : List ℕ` inside `{0, ..., cs.length - 1}`:
    the internal `chainCrossMat` evaluates to `C • ((Φ p_first)⁻¹ * Φ p_last).mat` with `C > 0`! -/
lemma internal_lazy_walk_telescoping {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {cs : List (Fin 6)} (hno_ep : ∀ c ∈ cs, isEndpoint6 c = false) (hnoadj : NoAdjEq cs) :
    ∀ (mid_idx : List ℕ) (p_s p_e : ℕ)
      (hps : p_s < cs.length) (hpe : p_e < cs.length)
      (hmid_lt : ∀ r ∈ mid_idx, r < cs.length),
      (List.IsChain (fun a b : ℕ => a ≤ b + 1 ∧ b ≤ a + 1) (p_s :: (mid_idx ++ [p_e]))) →
      let hs_ep := hno_ep _ (List.getElem_mem hps)
      let he_ep := hno_ep _ (List.getElem_mem hpe)
      ∃ C : ℝ, 0 < C ∧
        Matrix.reindex (internalBlockEquiv s (cs[p_s]'hps) hs_ep)
            (internalBlockEquiv s (cs[p_e]'hpe) he_ep)
            (chainCrossMat g T (cs[p_s]'hps)
              (mid_idx.attach.map (fun ⟨r, hr⟩ => cs[r]'(hmid_lt r hr)))
              (cs[p_e]'hpe)) =
          C • ((prefixStepOrth g cs p_s)⁻¹ * prefixStepOrth g cs p_e).mat
  | [], p_s, p_e, hps, hpe, _, hchain => by
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
    refine ⟨if p_s = p_e then 1 else gramScale, ?_, ?_⟩
    · split_ifs <;> norm_num [gramScale]
    · simpa [chainCrossMat] using
        internal_lazy_step_telescoping g T hno_ep hnoadj hps hpe hchain
  | q :: rest, p_s, p_e, hps, hpe, hmid_lt, hchain => by
    have hq_lt : q < cs.length := hmid_lt q List.mem_cons_self
    have hrest_lt : ∀ r ∈ rest, r < cs.length :=
      fun r hr => hmid_lt r (List.mem_cons_of_mem _ hr)
    simp only [List.cons_append, List.isChain_cons_cons] at hchain
    rcases hchain with ⟨hpq_adj, htail_chain⟩
    obtain ⟨C', hC', htail_eq⟩ :=
      internal_lazy_walk_telescoping g T hno_ep hnoadj rest q p_e hq_lt hpe hrest_lt htail_chain
    let c₁ : ℝ := if p_s = q then 1 else gramScale
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; split_ifs <;> norm_num [gramScale]
    refine ⟨c₁ * C', mul_pos hc₁_pos hC', ?_⟩
    have hq_ep : isEndpoint6 (cs[q]'hq_lt) = false := hno_ep _ (List.getElem_mem hq_lt)
    have hstep := internal_lazy_step_telescoping g T hno_ep hnoadj hps hq_lt hpq_adj
    have hattach_cons :
        (q :: rest).attach.map (fun ⟨r, hr⟩ => cs[r]'(hmid_lt r hr)) =
          (cs[q]'hq_lt) :: rest.attach.map (fun ⟨r, hr⟩ => cs[r]'(hrest_lt r hr)) := by
      simp [List.attach_cons]
    dsimp only
    rw [hattach_cons]
    change Matrix.reindex _ _
        (crossGram g T (cs[p_s]'hps) (cs[q]'hq_lt) *
          chainCrossMat g T (cs[q]'hq_lt)
            (rest.attach.map (fun ⟨r, hr⟩ => cs[r]'(hrest_lt r hr)))
            (cs[p_e]'hpe)) = _
    have hmul_re :
        Matrix.reindex (internalBlockEquiv s (cs[p_s]'hps) (hno_ep _ (List.getElem_mem hps)))
            (internalBlockEquiv s (cs[p_e]'hpe) (hno_ep _ (List.getElem_mem hpe)))
            (crossGram g T (cs[p_s]'hps) (cs[q]'hq_lt) *
              chainCrossMat g T (cs[q]'hq_lt)
                (rest.attach.map (fun ⟨r, hr⟩ => cs[r]'(hrest_lt r hr)))
                (cs[p_e]'hpe)) =
          Matrix.reindex (internalBlockEquiv s (cs[p_s]'hps) (hno_ep _ (List.getElem_mem hps)))
              (internalBlockEquiv s (cs[q]'hq_lt) hq_ep)
              (crossGram g T (cs[p_s]'hps) (cs[q]'hq_lt)) *
            Matrix.reindex (internalBlockEquiv s (cs[q]'hq_lt) hq_ep)
              (internalBlockEquiv s (cs[p_e]'hpe) (hno_ep _ (List.getElem_mem hpe)))
              (chainCrossMat g T (cs[q]'hq_lt)
                (rest.attach.map (fun ⟨r, hr⟩ => cs[r]'(hrest_lt r hr)))
                (cs[p_e]'hpe)) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul_re, hstep, htail_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← OrthMat.mat_mul]
    congr 2
    simp [mul_assoc]

/-- Extraction of a minimal contiguous subwalk connecting two distinct vertices `v₀ ≠ v₁`:
    given `v₀ ∈ ps` and `v₁ ∈ ps`, extracts `a :: mid ++ [b] <:+: ps` where
    `{a, b} = {v₀, v₁}` and neither `v₀` nor `v₁` appears in `mid`. -/
private lemma exists_minimal_two_point_infix {α : Type*} [DecidableEq α]
    {v₀ v₁ : α} (hne : v₀ ≠ v₁) {ps : List α} (h₀ : v₀ ∈ ps) (h₁ : v₁ ∈ ps) :
    ∃ (a b : α) (mid : List α),
      (a :: (mid ++ [b])) <:+: ps ∧
      ((a = v₀ ∧ b = v₁) ∨ (a = v₁ ∧ b = v₀)) ∧
      v₀ ∉ mid ∧ v₁ ∉ mid := by
  classical
  have hex : ∃ k : ℕ, ∃ u : List α, u <:+: ps ∧ v₀ ∈ u ∧ v₁ ∈ u ∧ u.length = k :=
    ⟨ps.length, ps, List.infix_refl ps, h₀, h₁, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨u, hu_inf, hu₀, hu₁, hu_len⟩ := Nat.find_spec hex
  have hmin : ∀ t : List α, t <:+: ps → v₀ ∈ t → v₁ ∈ t → k₀ ≤ t.length :=
    fun t ht ht₀ ht₁ => Nat.find_min' hex ⟨t, ht, ht₀, ht₁, rfl⟩
  have hu_ge2 : 2 ≤ u.length := by
    cases u with
    | nil => cases hu₀
    | cons x tail =>
      cases tail with
      | nil =>
        simp only [List.mem_singleton] at hu₀ hu₁
        exact False.elim (hne (hu₀.trans hu₁.symm))
      | cons _ _ => simp
  cases u with
  | nil => simp at hu_ge2
  | cons a rest =>
    have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hu_ge2
    let mid := rest.dropLast
    let b := rest.getLast hrest_ne
    have hrest_eq : rest = mid ++ [b] := (List.dropLast_append_getLast hrest_ne).symm
    rw [hrest_eq] at hu_inf hu₀ hu₁ hu_len
    have hnot_both_tail : ¬(v₀ ∈ mid ++ [b] ∧ v₁ ∈ mid ++ [b]) := by
      rintro ⟨ht₀, ht₁⟩
      have hsub_inf : (mid ++ [b]) <:+: ps := by
        rcases hu_inf with ⟨s₁, s₂, hs⟩
        exact ⟨s₁ ++ [a], s₂, by simpa [List.append_assoc] using hs⟩
      have hle := hmin (mid ++ [b]) hsub_inf ht₀ ht₁
      dsimp only [k₀] at hle
      rw [← hu_len] at hle; simp at hle
    have hnot_both_init : ¬(v₀ ∈ a :: mid ∧ v₁ ∈ a :: mid) := by
      rintro ⟨hi₀, hi₁⟩
      have hsub_inf : (a :: mid) <:+: ps := by
        rcases hu_inf with ⟨s₁, s₂, hs⟩
        exact ⟨s₁, b :: s₂, by simpa [List.cons_append, List.append_assoc] using hs⟩
      have hle := hmin (a :: mid) hsub_inf hi₀ hi₁
      dsimp only [k₀] at hle
      rw [← hu_len] at hle; simp at hle
    have ha_or : a = v₀ ∨ a = v₁ := by
      rcases List.mem_cons.mp hu₀ with rfl | h0t
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hu₁ with rfl | h1t
        · exact Or.inr rfl
        · exact False.elim (hnot_both_tail ⟨h0t, h1t⟩)
    have hb_or : b = v₀ ∨ b = v₁ := by
      rw [← List.cons_append] at hu₀ hu₁
      rcases List.mem_append.mp hu₀ with h0i | h0b
      · rcases List.mem_append.mp hu₁ with h1i | h1b
        · exact False.elim (hnot_both_init ⟨h0i, h1i⟩)
        · simp only [List.mem_singleton] at h1b; exact Or.inr h1b.symm
      · simp only [List.mem_singleton] at h0b; exact Or.inl h0b.symm
    rcases ha_or with rfl | rfl <;> rcases hb_or with rfl | rfl
    · exact False.elim (hnot_both_tail ⟨by simp, by
        rcases List.mem_cons.mp hu₁ with h10 | h1t
        · exact False.elim (hne h10.symm)
        · exact h1t⟩)
    · refine ⟨a, b, mid, hu_inf, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro hm0; exact hnot_both_tail ⟨List.mem_append_left _ hm0, by simp⟩
      · intro hm1; exact hnot_both_init ⟨List.mem_cons_self, List.mem_cons_of_mem _ hm1⟩
    · refine ⟨a, b, mid, hu_inf, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro hm0; exact hnot_both_init ⟨List.mem_cons_of_mem _ hm0, List.mem_cons_self⟩
      · intro hm1; exact hnot_both_tail ⟨by simp, List.mem_append_left _ hm1⟩
    · exact False.elim (hnot_both_tail ⟨by
        rcases List.mem_cons.mp hu₀ with h01 | h0t
        · exact False.elim (hne h01)
        · exact h0t, by simp⟩)

lemma isLazyAdj_infix {L : ℕ} :
    ∀ {u w : List (Fin L)}, u <:+: w → IsLazyAdj w → IsLazyAdj u := by
  have hsuff : ∀ {u w : List (Fin L)}, u <+: w → IsLazyAdj w → IsLazyAdj u := by
    intro u
    induction u with
    | nil => intros; trivial
    | cons a us ih =>
      intro w hpre hadj
      rcases hpre with ⟨t, rfl⟩
      cases us with
      | nil => trivial
      | cons b us' =>
        simp only [List.cons_append] at hadj
        exact ⟨hadj.1, ih ⟨t, rfl⟩ hadj.2⟩
  have hdrop_adj : ∀ (s t : List (Fin L)), IsLazyAdj (s ++ t) → IsLazyAdj t := by
    intro s
    induction s with
    | nil => intro t h; simpa using h
    | cons x xs ih =>
      intro t h
      cases xs with
      | nil =>
        cases t with
        | nil => trivial
        | cons y ys => exact h.2
      | cons z zs =>
        exact ih t h.2
  rintro u w ⟨s, t, rfl⟩ hadj
  exact hsuff ⟨t, rfl⟩ (hdrop_adj s (u ++ t) (by simpa [List.append_assoc] using hadj))

private lemma reindex_chainCrossMat_congr {s : ℕ} (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    {i₁ i₂ j₁ j₂ : Fin 6} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (hi₁ : isEndpoint6 i₁ = false) (hi₂ : isEndpoint6 i₂ = false)
    (hj₁ : isEndpoint6 j₁ = false) (hj₂ : isEndpoint6 j₂ = false)
    (mid : List (Fin 6)) :
    Matrix.reindex (internalBlockEquiv s i₁ hi₁) (internalBlockEquiv s j₁ hj₁)
      (chainCrossMat g T i₁ mid j₁) =
    Matrix.reindex (internalBlockEquiv s i₂ hi₂) (internalBlockEquiv s j₂ hj₂)
      (chainCrossMat g T i₂ mid j₂) := by
  subst hi; subst hj; rfl

/-- **Theorem 3d (`T ∈ H` Synergistic Activation & Full-Spanning Breakdown)**:
    Whenever `T ∈ Subgroup.closure (Set.range g)`, there exists an explicit finite-dimensional
    pairwise non-orthogonal 6-hypothesis auxiliary experiment `J : Experiment 6 d_J` such that
    `HasSpanningWord J` (and `HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J)`), whereas
    `¬ HasSpanningWord (sixBlockExp hs g T ⊗ₑ J)`! -/
theorem separating_path_of_mem {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) {T : SOGroup 6 ℝ}
    (hT_mem : T ∈ Subgroup.closure (Set.range g)) :
    ∃ (n : ℕ) (color : Fin n → Fin 6),
      (∀ i, ∃ p, color p = i) ∧
      let J := expDirectSum (pathColorExp color) (missingOneMarkerExp 6)
      IsPairwiseNonOrthogonal J ∧
      HasSpanningWord J ∧
      HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J) ∧
      ¬ HasSpanningWord (sixBlockExp hs g T ⊗ₑ J) := by
  obtain ⟨U_star, hU_star, hzero_amp⟩ :=
    (slot_frobenius_zero_amplitude_iff hs g T).1.mpr hT_mem
  obtain ⟨gens, hgens_prod⟩ := exists_signed_word_of_mem_gadgetSubgroup g hU_star
  let cs := internalPathList6 gens
  let fullL := fullPathList6 gens
  let L_len := fullL.length
  have hcs_len : 7 ≤ cs.length := by
    simp [cs, internalPathList6]
  have hL_eq : L_len = cs.length + 2 := by
    simp [L_len, fullL, fullPathList6, cs]
  have hL_ge9 : 9 ≤ L_len := by omega
  let wColor : Fin L_len → Fin 6 := fun p => fullL[p.val]'p.isLt
  -- Characterization of endpoint positions in `wColor`: `0` iff `p.val = 0`, `5` iff `p.val = cs.length + 1`
  have hwColor_val : ∀ p : Fin L_len,
      wColor p =
        if hp0 : p.val = 0 then 0
        else if hplast : p.val = cs.length + 1 then 5
        else cs[p.val - 1]'(by omega) := by
    have hfull_eq : fullL = (0 : Fin 6) :: (cs ++ [5]) := rfl
    rintro ⟨_ | k, hp_lt⟩
    · rfl
    · change fullL[k + 1]'hp_lt = _
      by_cases hk : k = cs.length
      · subst hk
        simp [hfull_eq]
      · have hlt : k < cs.length := by omega
        simp [hfull_eq, hk, List.getElem_append_left hlt]
  have hwColor_zero_iff : ∀ p : Fin L_len, wColor p = 0 ↔ p.val = 0 := by
    intro p
    rw [hwColor_val p]
    by_cases hp0 : p.val = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte]
      by_cases hpl : p.val = cs.length + 1
      · simp [hpl]
      · simp only [hpl, ↓reduceDIte, iff_false]
        intro hc0
        have hep := internalPathList6_no_endpoints gens (cs[p.val - 1]'(by omega))
          (List.getElem_mem _)
        rw [hc0] at hep; simp [isEndpoint6] at hep
  have hwColor_five_iff : ∀ p : Fin L_len, wColor p = 5 ↔ p.val = cs.length + 1 := by
    intro p
    rw [hwColor_val p]
    by_cases hp0 : p.val = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte]
      by_cases hpl : p.val = cs.length + 1
      · simp [hpl]
      · simp only [hpl, ↓reduceDIte, iff_false]
        intro hc5
        have hep := internalPathList6_no_endpoints gens (cs[p.val - 1]'(by omega))
          (List.getElem_mem _)
        rw [hc5] at hep; simp [isEndpoint6] at hep
  have hwColor_surj : ∀ i : Fin 6, ∃ p : Fin L_len, wColor p = i := by
    intro i
    have hmem_full : i ∈ fullL := by
      fin_cases i
      · simp [fullL, fullPathList6]
      · simp [fullL, fullPathList6, internalPathList6]
      · simp [fullL, fullPathList6, internalPathList6]
      · simp [fullL, fullPathList6, internalPathList6]
      · simp [fullL, fullPathList6, internalPathList6]
      · simp [fullL, fullPathList6]
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_full
    exact ⟨⟨idx, hidx_lt⟩, hidx_eq⟩
  -- Define `J := expDirectSum (pathColorExp wColor) (missingOneMarkerExp 6)`
  let J : Experiment 6 (L_len + 6) :=
    expDirectSum (pathColorExp wColor) (missingOneMarkerExp 6)
  have hJ_no : IsPairwiseNonOrthogonal J :=
    isPairwiseNonOrthogonal_expDirectSum_right
      (isValidExperiment_pathColorExp wColor hwColor_surj)
      (isPairwiseNonOrthogonal_missingOneMarkerExp (by decide : 3 ≤ 6))
  -- Prove `HasSpanningWord J` via the straight-line walk `List.finRange L_len`
  have hfinRange_adj : ∀ n : ℕ, IsLazyAdj (List.finRange n) := by
    have hpmap_adj : ∀ (m start n : ℕ) (hb : start + m ≤ n),
        IsLazyAdj ((List.range m).pmap (fun k hk => (⟨start + k, hk⟩ : Fin n))
          (fun k hk => by simp at hk; omega)) := by
      intro m
      induction m with
      | zero => intros; trivial
      | succ m ih =>
        intro start n hb
        cases m with
        | zero => simp [IsLazyAdj]
        | succ m' =>
          have hcons : ∀ (r s : ℕ) (h : s + (r + 1) ≤ n),
              (List.range (r + 1)).pmap (fun k hk => (⟨s + k, hk⟩ : Fin n))
                (fun k hk => by simp at hk; omega) =
              ⟨s, by omega⟩ ::
                (List.range r).pmap (fun k hk => (⟨(s + 1) + k, hk⟩ : Fin n))
                  (fun k hk => by simp at hk; omega) := by
            intro r s h
            apply List.ext_getElem
            · simp
            · intro idx _ _
              cases idx with
              | zero => simp
              | succ idx' => simp; omega
          rw [hcons (m' + 1) start hb, hcons m' (start + 1) (by omega)]
          refine ⟨⟨by simp; omega, by simp⟩, ?_⟩
          rw [← hcons m' (start + 1) (by omega)]
          exact ih (start + 1) n (by omega)
    intro n
    have heq : List.finRange n =
        (List.range n).pmap (fun k hk => (⟨0 + k, hk⟩ : Fin n))
          (fun k hk => by simp at hk; omega) := by
      apply List.ext_getElem
      · simp
      · intro idx _ _; simp
    rw [heq]
    exact hpmap_adj n 0 n (by omega)
  have hJ_span : HasSpanningWord J := by
    let w₀ := (List.finRange L_len).map wColor
    have hw₀_span : IsSpanningWord w₀ := by
      intro i
      obtain ⟨p, rfl⟩ := hwColor_surj i
      exact List.mem_map_of_mem (List.mem_finRange p)
    have hw₀_ne : w₀ ≠ [] := by
      intro hnil; exact List.not_mem_nil (hnil ▸ hw₀_span 0)
    have hpath_ne : matWordProd (pathColorExp wColor) w₀ ≠ 0 :=
      (matWordProd_pathColorExp_ne_zero_iff wColor hwColor_surj hw₀_ne).mpr
        ⟨List.finRange L_len, rfl, hfinRange_adj L_len⟩
    have hJ_ne : matWordProd J w₀ ≠ 0 :=
      (matWordProd_expDirectSum_ne_zero_iff _ _ hw₀_ne).mpr (Or.inl hpath_ne)
    exact ⟨w₀, hw₀_span, hJ_ne⟩
  have hKJ_span : HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J) := by
    rcases hJ_span with ⟨w₀, hw₀_span, hw₀_ne⟩
    refine ⟨w₀, hw₀_span, ?_⟩
    rw [matWordProd_expTensor, matTensor_ne_zero_iff, matWordProd_trivialOneDimExp]
    exact ⟨one_matrix_ne_zero Nat.one_pos, hw₀_ne⟩
  -- Key Proof: `¬ HasSpanningWord (sixBlockExp hs g T ⊗ₑ J)`!
  refine ⟨L_len, wColor, hwColor_surj, hJ_no, hJ_span, hKJ_span, ?_⟩
  rintro ⟨w, hw_span, hLJ_ne⟩
  rw [matWordProd_expTensor, matTensor_ne_zero_iff] at hLJ_ne
  rcases hLJ_ne with ⟨hL_ne, hJ_w_ne⟩
  have hw_ne : w ≠ [] := by intro hnil; exact List.not_mem_nil (hnil ▸ hw_span 0)
  rw [matWordProd_expDirectSum_ne_zero_iff _ _ hw_ne] at hJ_w_ne
  have hmarker_zero : matWordProd (missingOneMarkerExp 6) w = 0 :=
    matWordProd_missingOneMarkerExp_eq_zero_of_spanning hw_span
  have hpath_w_ne : matWordProd (pathColorExp wColor) w ≠ 0 :=
    hJ_w_ne.resolve_right (fun h => h hmarker_zero)
  obtain ⟨ps, hps_map, hps_adj⟩ :=
    (matWordProd_pathColorExp_ne_zero_iff wColor hwColor_surj hw_ne).mp hpath_w_ne
  -- Locate endpoint vertices `p₀ = 0` and `p₅ = cs.length + 1` in `ps`
  let p₀ : Fin L_len := ⟨0, by omega⟩
  let p₅ : Fin L_len := ⟨cs.length + 1, by omega⟩
  have hp₀_ne_p₅ : p₀ ≠ p₅ := by simp [p₀, p₅]
  have hp₀_mem : p₀ ∈ ps := by
    have h0_w : (0 : Fin 6) ∈ ps.map wColor := by rw [hps_map]; exact hw_span 0
    rcases List.mem_map.mp h0_w with ⟨q, hq_in, hq_c⟩
    have hqv : q.val = 0 := (hwColor_zero_iff q).mp hq_c
    have hqp : q = p₀ := Fin.ext hqv
    rwa [← hqp]
  have hp₅_mem : p₅ ∈ ps := by
    have h5_w : (5 : Fin 6) ∈ ps.map wColor := by rw [hps_map]; exact hw_span 5
    rcases List.mem_map.mp h5_w with ⟨q, hq_in, hq_c⟩
    have hqv : q.val = cs.length + 1 := (hwColor_five_iff q).mp hq_c
    have hqp : q = p₅ := Fin.ext hqv
    rwa [← hqp]
  obtain ⟨a, b, mid_ps, hsub_inf, hab_cases, hp₀_not, hp₅_not⟩ :=
    exists_minimal_two_point_infix hp₀_ne_p₅ hp₀_mem hp₅_mem
  have hsub_adj : IsLazyAdj (a :: (mid_ps ++ [b])) := isLazyAdj_infix hsub_inf hps_adj
  -- Show `(a :: mid_ps ++ [b]).map wColor <:+: w`, so its `matWordProd` on `sixBlockExp` must be non-zero
  have hsub_word_inf : ((a :: (mid_ps ++ [b])).map wColor) <:+: w := by
    rcases hsub_inf with ⟨s₁, s₂, hs⟩
    rw [← hps_map, ← hs]
    exact ⟨s₁.map wColor, s₂.map wColor, by simp [List.map_append]⟩
  have hL_sub_ne : matWordProd (sixBlockExp hs g T) ((a :: (mid_ps ++ [b])).map wColor) ≠ 0 :=
    matWordProd_ne_zero_of_infix hsub_word_inf hL_ne
  simp only [List.map_cons, List.map_append, List.map_nil] at hL_sub_ne
  rw [matWordProd_sixBlockExp_two_or_more_ne_zero_iff hs g T
    (wColor a) (wColor b) (mid_ps.map wColor)] at hL_sub_ne
  -- `mid_ps` cannot be empty because `|a - b| = cs.length + 1 ≥ 8 > 1`!
  have hmid_ps_ne : mid_ps ≠ [] := by
    intro hnil
    subst hnil
    simp only [List.nil_append, IsLazyAdj] at hsub_adj
    rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (dsimp [p₀, p₅] at hsub_adj; omega)
  -- Every vertex `q ∈ mid_ps` satisfies `1 ≤ q.val ∧ q.val ≤ cs.length`
  have hmid_bounds : ∀ q ∈ mid_ps, 1 ≤ q.val ∧ q.val ≤ cs.length := by
    intro q hq
    have hq_ne0 : q.val ≠ 0 := by
      intro h
      have hqp : q = p₀ := Fin.ext h
      exact hp₀_not (hqp ▸ hq)
    have hq_nel : q.val ≠ cs.length + 1 := by
      intro h
      have hqp : q = p₅ := Fin.ext h
      exact hp₅_not (hqp ▸ hq)
    have hlt := q.isLt
    omega
  -- Convert `mid_ps` (`q_s :: inner_ps ++ [q_e]`) to `ℕ` indices `r = q.val - 1 < cs.length`
  cases hmid_eq : mid_ps with
  | nil => exact hmid_ps_ne hmid_eq
  | cons q_s rest_ps =>
    -- Notice `rest_ps` CANNOT be `[]`, because a single `q_s` cannot be adjacent to both `0` and `cs.length + 1 ≥ 8`!
    have hrest_ps_ne : rest_ps ≠ [] := by
      intro hnil
      subst hnil
      rw [hmid_eq] at hsub_adj
      simp only [List.cons_append, List.nil_append, IsLazyAdj] at hsub_adj
      rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp [p₀, p₅] at hsub_adj; omega)
    let inner_ps := rest_ps.dropLast
    let q_e := rest_ps.getLast hrest_ps_ne
    have hrest_split : rest_ps = inner_ps ++ [q_e] :=
      (List.dropLast_append_getLast hrest_ps_ne).symm
    have hmid_split : q_s :: rest_ps = [q_s] ++ inner_ps ++ [q_e] := by
      rw [hrest_split]; simp
    have hqs_in : q_s ∈ mid_ps := by rw [hmid_eq]; exact List.mem_cons_self
    have hqe_in : q_e ∈ mid_ps := by
      rw [hmid_eq]; exact List.mem_cons_of_mem _ (List.getLast_mem hrest_ps_ne)
    have hinner_in : ∀ q ∈ inner_ps, q ∈ mid_ps := by
      intro q hq
      rw [hmid_eq]
      exact List.mem_cons_of_mem _ (List.dropLast_subset rest_ps hq)
    have hqs_b := hmid_bounds q_s hqs_in
    have hqe_b := hmid_bounds q_e hqe_in
    let idx_s : ℕ := q_s.val - 1
    let idx_e : ℕ := q_e.val - 1
    let mid_idx : List ℕ := inner_ps.map (fun q => q.val - 1)
    have hidxs_lt : idx_s < cs.length := by dsimp [idx_s]; omega
    have hidxe_lt : idx_e < cs.length := by dsimp [idx_e]; omega
    have hmid_idx_lt : ∀ r ∈ mid_idx, r < cs.length := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      have hb := hmid_bounds q (hinner_in q hq)
      omega
    -- Check `wColor q = cs[q.val - 1]` for all `q ∈ mid_ps`
    have hwColor_mid : ∀ (q : Fin L_len) (hq : q ∈ mid_ps),
        wColor q = cs[q.val - 1]'(by have := hmid_bounds q hq; omega) := by
      intro q hq
      have hb := hmid_bounds q hq
      rw [hwColor_val q]
      have h0 : q.val ≠ 0 := by omega
      have hl : q.val ≠ cs.length + 1 := by omega
      simp [h0, hl]
    have hU_end : prefixStepOrth g cs (cs.length - 1) = U_star := by
      rw [prefixStepOrth_last_eq_listStepOrthProd g cs (by omega)]
      exact (listStepOrthProd_internalPathList6 g gens).trans hgens_prod
    have hU_zero : prefixStepOrth g cs 0 = 1 := rfl
    have hs_ep : isEndpoint6 (wColor q_s) = false := by
      rw [hwColor_mid q_s hqs_in]
      exact internalPathList6_no_endpoints gens _ (List.getElem_mem hidxs_lt)
    have he_ep : isEndpoint6 (wColor q_e) = false := by
      rw [hwColor_mid q_e hqe_in]
      exact internalPathList6_no_endpoints gens _ (List.getElem_mem hidxe_lt)
    have hmid_adj : IsLazyAdj (q_s :: (inner_ps ++ [q_e])) := by
      have h1 : (q_s :: (inner_ps ++ [q_e])) <:+: (a :: (mid_ps ++ [b])) := by
        refine ⟨[a], [b], ?_⟩
        rw [hmid_eq, hrest_split]
        simp [List.append_assoc]
      exact isLazyAdj_infix h1 hsub_adj
    have hchain_fin : ∀ (xs : List (Fin L_len)),
        (∀ q ∈ xs, 1 ≤ q.val) → IsLazyAdj xs →
        List.IsChain (fun u v : ℕ => u ≤ v + 1 ∧ v ≤ u + 1) (xs.map (fun q => q.val - 1)) := by
      intro xs
      induction xs with
      | nil => intros; simp
      | cons u us ih =>
        intro hge1 hadj
        cases us with
        | nil => simp
        | cons v vs =>
          simp only [List.map_cons, List.isChain_cons_cons]
          have hu1 : 1 ≤ u.val := hge1 u List.mem_cons_self
          have hv1 : 1 ≤ v.val := hge1 v (List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨⟨by have := hadj.1.1; omega, by have := hadj.1.2; omega⟩, ?_⟩
          exact ih (fun q hq => hge1 q (List.mem_cons_of_mem _ hq)) hadj.2
    have hchain_idx : List.IsChain (fun u v : ℕ => u ≤ v + 1 ∧ v ≤ u + 1)
        (idx_s :: (mid_idx ++ [idx_e])) := by
      have h1 := hchain_fin (q_s :: (inner_ps ++ [q_e])) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hqs_b.1
        · rcases List.mem_append.mp hq' with hqi | hqe
          · exact (hmid_bounds q (hinner_in q hqi)).1
          · rw [List.mem_singleton.mp hqe]; exact hqe_b.1) hmid_adj
      simpa [idx_s, idx_e, mid_idx, List.map_append] using h1
    obtain ⟨C, hC, htele⟩ := internal_lazy_walk_telescoping g T
      (internalPathList6_no_endpoints gens) (internalPathList6_noAdjEq gens)
      mid_idx idx_s idx_e hidxs_lt hidxe_lt hmid_idx_lt hchain_idx
    have hmap_eq : mid_idx.attach.map (fun ⟨r, hr⟩ => cs[r]'(hmid_idx_lt r hr)) =
        inner_ps.map wColor := by
      apply List.ext_getElem
      · simp [mid_idx]
      · intro n h1 h2
        simp only [List.getElem_map, List.getElem_attach]
        have hn_in : n < inner_ps.length := by simpa using h2
        have hq_mem : inner_ps[n]'hn_in ∈ mid_ps := hinner_in _ (List.getElem_mem hn_in)
        rw [hwColor_mid (inner_ps[n]'hn_in) hq_mem]
        congr 1
        simp [mid_idx]
    rw [hmap_eq] at htele
    have hcs_s : cs[idx_s]'hidxs_lt = wColor q_s := (hwColor_mid q_s hqs_in).symm
    have hcs_e : cs[idx_e]'hidxe_lt = wColor q_e := (hwColor_mid q_e hqe_in).symm
    have htele_mat :
        Matrix.reindex (internalBlockEquiv s (wColor q_s) hs_ep)
          (internalBlockEquiv s (wColor q_e) he_ep)
          (chainCrossMat g T (wColor q_s) (inner_ps.map wColor) (wColor q_e)) =
        C • ((prefixStepOrth g cs idx_s)⁻¹ * prefixStepOrth g cs idx_e).mat := by
      rw [← reindex_chainCrossMat_congr g T hcs_s hcs_e
        (internalPathList6_no_endpoints gens _ (List.getElem_mem hidxs_lt)) hs_ep
        (internalPathList6_no_endpoints gens _ (List.getElem_mem hidxe_lt)) he_ep
        (inner_ps.map wColor)]
      exact htele
    have hmid_map_eq : mid_ps.map wColor =
        (wColor q_s) :: (inner_ps.map wColor ++ [wColor q_e]) := by
      rw [hmid_eq, hrest_split]
      simp [List.map_append]
    rw [hmid_map_eq] at hL_sub_ne
    change crossGram g T (wColor a) (wColor q_s) *
        chainCrossMat g T (wColor q_s) (inner_ps.map wColor ++ [wColor q_e]) (wColor b) ≠ 0
      at hL_sub_ne
    rw [chainCrossMat_append g T (inner_ps.map wColor) (wColor q_s) (wColor q_e) (wColor b) []]
      at hL_sub_ne
    change crossGram g T (wColor a) (wColor q_s) *
        (chainCrossMat g T (wColor q_s) (inner_ps.map wColor) (wColor q_e) *
          crossGram g T (wColor q_e) (wColor b)) ≠ 0 at hL_sub_ne
    -- Extract adjacency of `a` with `q_s` and `q_e` with `b` from `hsub_adj`
    have ha_qs_adj : a.val ≤ q_s.val + 1 ∧ q_s.val ≤ a.val + 1 := by
      rw [hmid_eq] at hsub_adj
      exact hsub_adj.1
    have hqe_b_adj : q_e.val ≤ b.val + 1 ∧ b.val ≤ q_e.val + 1 := by
      have hpair_inf : [q_e, b] <:+: (a :: (mid_ps ++ [b])) := by
        refine ⟨a :: (q_s :: inner_ps), [], ?_⟩
        rw [hmid_eq, hrest_split]
        simp [List.append_assoc]
      exact (isLazyAdj_infix hpair_inf hsub_adj).1
    rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- Forward orientation: `a = p₀` (`wColor a = 0`), `b = p₅` (`wColor b = 5`)
      have hqs1 : q_s.val = 1 := by dsimp [p₀] at ha_qs_adj; omega
      have hqe_end : q_e.val = cs.length := by dsimp [p₅] at hqe_b_adj; omega
      have hidxs0 : idx_s = 0 := by dsimp [idx_s]; omega
      have hidxe_last : idx_e = cs.length - 1 := by dsimp [idx_e]; omega
      have hwa : wColor p₀ = 0 := (hwColor_zero_iff p₀).mpr rfl
      have hwb : wColor p₅ = 5 := (hwColor_five_iff p₅).mpr rfl
      have hprod_orth : (prefixStepOrth g cs idx_s)⁻¹ * prefixStepOrth g cs idx_e = U_star := by
        rw [hidxs0, hidxe_last, hU_zero, hU_end, inv_one, one_mul]
      rw [hprod_orth] at htele_mat
      have hs05 := (endpoint_sandwich_of_reindex_eq g T hs_ep he_ep htele_mat).2.1
      have hmat0 : crossGram g T 0 (wColor q_s) *
          (chainCrossMat g T (wColor q_s) (inner_ps.map wColor) (wColor q_e) *
            crossGram g T (wColor q_e) 5) = 0 := by
        rw [hs05, gramScale_row_orth_col_mat]
        ext x y
        have hx0 : x = (0 : Fin 1) := Subsingleton.elim _ _
        have hy0 : y = (0 : Fin 1) := Subsingleton.elim _ _
        subst hx0; subst hy0
        rw [Matrix.smul_apply, rowMat_mul_orth_mul_colMat, hzero_amp]
        simp
      rw [hwa, hwb] at hL_sub_ne
      exact hL_sub_ne hmat0
    · -- Reverse orientation: `a = p₅` (`wColor a = 5`), `b = p₀` (`wColor b = 0`)
      have hqs_end : q_s.val = cs.length := by dsimp [p₅] at ha_qs_adj; omega
      have hqe1 : q_e.val = 1 := by dsimp [p₀] at hqe_b_adj; omega
      have hidxs_last : idx_s = cs.length - 1 := by dsimp [idx_s]; omega
      have hidxe0 : idx_e = 0 := by dsimp [idx_e]; omega
      have hwa : wColor p₅ = 5 := (hwColor_five_iff p₅).mpr rfl
      have hwb : wColor p₀ = 0 := (hwColor_zero_iff p₀).mpr rfl
      have hprod_orth : (prefixStepOrth g cs idx_s)⁻¹ * prefixStepOrth g cs idx_e = U_star⁻¹ := by
        rw [hidxs_last, hidxe0, hU_end, hU_zero, mul_one]
      rw [hprod_orth] at htele_mat
      have hs50 := (endpoint_sandwich_of_reindex_eq g T hs_ep he_ep htele_mat).2.2.1
      have hmat0 : crossGram g T 5 (wColor q_s) *
          (chainCrossMat g T (wColor q_s) (inner_ps.map wColor) (wColor q_e) *
            crossGram g T (wColor q_e) 0) = 0 := by
        rw [hs50, gramScale_row_orth_col_mat]
        ext x y
        have hx0 : x = (0 : Fin 1) := Subsingleton.elim _ _
        have hy0 : y = (0 : Fin 1) := Subsingleton.elim _ _
        subst hx0; subst hy0
        rw [Matrix.smul_apply, rowMat_mul_orth_mul_colMat, dot_vVec_orth_uVec_eq,
          inv_inv, hzero_amp]
        simp
      rw [hwa, hwb] at hL_sub_ne
      exact hL_sub_ne hmat0

theorem exists_separating_aux_catalyst_of_mem {s : ℕ} (hs : 1 ≤ s)
    (g : Fin s → SOGroup 6 ℝ) {T : SOGroup 6 ℝ}
    (hT_mem : T ∈ Subgroup.closure (Set.range g)) :
    ∃ (d_J : ℕ) (J : Experiment 6 d_J),
      IsPairwiseNonOrthogonal J ∧
      HasSpanningWord J ∧
      HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J) ∧
      ¬ HasSpanningWord (sixBlockExp hs g T ⊗ₑ J) := by
  obtain ⟨n, color, _, claim⟩ := separating_path_of_mem hs g hT_mem
  exact ⟨n + 6, expDirectSum (pathColorExp color) (missingOneMarkerExp 6), claim⟩

/-! ## 4. Fixed Rational 6-Hypothesis Task `(X_*, Y_*)` (`> 32×` Rate Separation) & Undecidability Reduction -/

/-- General Kraus operator `(y, x)` for a column-stochastic Markov transition matrix `W`. -/
def classicalKraus {d₁ d₂ : ℕ} (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    (p : Fin (d₂ * d₁)) : Matrix (Fin d₂) (Fin d₁) ℂ :=
  let y := (finProdFinEquiv.symm p).1
  let x := (finProdFinEquiv.symm p).2
  Matrix.of fun i j => if i = y ∧ j = x then (Real.sqrt (W y x) : ℂ) else 0

/-- Physical CPTP channel realizing any column-stochastic classical transition matrix `W`. -/
def classicalCPTP {d₁ d₂ : ℕ} (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    (hW_nn : ∀ y x, 0 ≤ W y x)
    (hW_col : ∀ x : Fin d₁, ∑ y : Fin d₂, W y x = 1) :
    CPTPMap d₁ d₂ where
  r := d₂ * d₁
  K := classicalKraus W
  trace_preserving := by
    ext a b
    rw [Matrix.sum_apply, ← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type]
    have hterm : ∀ (y : Fin d₂) (x : Fin d₁),
        (((classicalKraus W (finProdFinEquiv (y, x)))ᴴ *
          classicalKraus W (finProdFinEquiv (y, x))) a b) =
        if a = x ∧ b = x then (W y x : ℂ) else 0 := by
      intro y x
      simp only [Matrix.mul_apply, conjTranspose_apply, classicalKraus,
        Equiv.symm_apply_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single y]
      · by_cases hax : a = x <;> by_cases hbx : b = x
        · simp only [true_and, hax, hbx, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
          norm_cast
          exact Real.mul_self_sqrt (hW_nn y x)
        · simp [hax, hbx]
        · simp [hax, hbx]
        · simp [hax, hbx]
      · intro i _ hiy; simp [hiy]
      · intro h; exact False.elim (h (Finset.mem_univ y))
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab
      simp only [and_self, Matrix.one_apply_eq]
      have hswap : ∀ y : Fin d₂,
          (∑ x : Fin d₁, if a = x then (W y x : ℂ) else 0) = (W y a : ℂ) := by
        intro y
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [hxa.symm]
        · intro h; exact False.elim (h (Finset.mem_univ a))
      simp_rw [hswap]
      norm_cast
      exact hW_col a
    · rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hax : a = x
      · subst hax; simp [Ne.symm hab]
      · simp [hax]

/-- Action of `classicalCPTP W` on any real diagonal operator `diag(q)`. -/
lemma classicalCPTP_apply_diagonal {d₁ d₂ : ℕ} (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    (hW_nn : ∀ y x, 0 ≤ W y x)
    (hW_col : ∀ x : Fin d₁, ∑ y : Fin d₂, W y x = 1)
    (q : Fin d₁ → ℝ) :
    (classicalCPTP W hW_nn hW_col).apply (Matrix.diagonal fun x => (q x : ℂ)) =
      Matrix.diagonal fun y => ((∑ x : Fin d₁, W y x * q x : ℝ) : ℂ) := by
  ext y₁ y₂
  rw [CPTPMap.apply, Matrix.sum_apply]
  change (∑ p : Fin (d₂ * d₁),
    (classicalKraus W p * Matrix.diagonal (fun x => (q x : ℂ)) *
      (classicalKraus W p)ᴴ) y₁ y₂) = _
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (y : Fin d₂) (x : Fin d₁),
      ((classicalKraus W (finProdFinEquiv (y, x)) *
        Matrix.diagonal (fun x' => (q x' : ℂ)) *
        (classicalKraus W (finProdFinEquiv (y, x)))ᴴ) y₁ y₂) =
      if y₁ = y ∧ y₂ = y then ((W y x * q x : ℝ) : ℂ) else 0 := by
    intro y x
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · have hleft : (classicalKraus W (finProdFinEquiv (y, x)) *
          Matrix.diagonal (fun x' => (q x' : ℂ))) y₁ x =
          if y₁ = y then (Real.sqrt (W y x) : ℂ) * (q x : ℂ) else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · simp [classicalKraus]
        · intro j _ hjx; simp [Matrix.diagonal_apply_ne _ hjx]
        · intro h; exact False.elim (h (Finset.mem_univ x))
      rw [hleft]
      simp only [conjTranspose_apply, classicalKraus, Equiv.symm_apply_apply,
        Matrix.of_apply, and_true, RCLike.star_def]
      by_cases hy₁ : y₁ = y <;> by_cases hy₂ : y₂ = y
      · simp only [hy₁, hy₂, and_self, ↓reduceIte, Complex.conj_ofReal]
        have hsq : Real.sqrt (W y x) * q x * Real.sqrt (W y x) = W y x * q x := by
          calc Real.sqrt (W y x) * q x * Real.sqrt (W y x)
              = (Real.sqrt (W y x) * Real.sqrt (W y x)) * q x := by ring
            _ = W y x * q x := by rw [Real.mul_self_sqrt (hW_nn y x)]
        norm_cast
      · simp [hy₁, hy₂]
      · simp [hy₁, hy₂]
      · simp [hy₁, hy₂]
    · intro j _ hjx
      have hr : ((classicalKraus W (finProdFinEquiv (y, x)))ᴴ) j y₂ = 0 := by
        simp [conjTranspose_apply, classicalKraus, hjx]
      rw [hr, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ x))
  simp_rw [hterm]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [and_self, Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single y₁]
    · simp only [↓reduceIte]; push_cast; rfl
    · intro y _ hy; simp [hy.symm]
    · intro h; exact False.elim (h (Finset.mem_univ y₁))
  · rw [Matrix.diagonal_apply_ne _ hy]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hy₁ : y₁ = y
    · subst hy₁; simp [Ne.symm hy]
    · simp [hy₁]

lemma isPSD_real_diagonal {d : ℕ} (p : Fin d → ℝ) (hp : ∀ x : Fin d, 0 ≤ p x) :
    IsPSD (Matrix.diagonal fun x => (p x : ℂ)) := by
  refine ⟨?_, fun v => ?_⟩
  · ext a b
    by_cases hab : a = b
    · subst hab; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
        Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  · simp only [vecQuad, mulVec, dotProduct, Matrix.diagonal_apply,
      Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hmul : starRingEnd ℂ (v x) * ((p x : ℂ) * v x) =
          (p x : ℂ) * (v x * starRingEnd ℂ (v x)) := by ring
      rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (hp x) (Complex.normSq_nonneg (v x))
    · intro y _ hy; simp [hy.symm]
    · intro h; exact False.elim (h (Finset.mem_univ x))

lemma isFaithfulState_real_diagonal {d : ℕ} (p : Fin d → ℝ)
    (hp_pos : ∀ x : Fin d, 0 < p x) (hp_sum : ∑ x : Fin d, p x = 1) :
    IsFaithfulState (Matrix.diagonal fun x => (p x : ℂ)) := by
  refine ⟨⟨(isPSD_real_diagonal p fun x => le_of_lt (hp_pos x)).1, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
    simp only [vecQuad, mulVec, dotProduct, Matrix.diagonal_apply,
      Pi.star_apply, RCLike.star_def, Finset.mul_sum, Complex.re_sum]
    have hterm : ∀ x : Fin d,
        (∑ y : Fin d, (starRingEnd ℂ (v x) * ((if x = y then (p x : ℂ) else 0) * v y)).re) =
        p x * Complex.normSq (v x) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have hmul : starRingEnd ℂ (v x) * ((p x : ℂ) * v x) =
            (p x : ℂ) * (v x * starRingEnd ℂ (v x)) := by ring
        rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      · intro y _ hy; simp [hy.symm]
      · intro h; exact False.elim (h (Finset.mem_univ x))
    simp_rw [hterm]
    exact Finset.sum_pos'
      (fun x _ => mul_nonneg (le_of_lt (hp_pos x)) (Complex.normSq_nonneg (v x)))
      ⟨x₀, Finset.mem_univ x₀, mul_pos (hp_pos x₀) (Complex.normSq_pos.mpr hx₀)⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte]
    exact_mod_cast hp_sum

lemma matTensor_real_diagonal {d₁ d₂ : ℕ} (p : Fin d₁ → ℝ) (q : Fin d₂ → ℝ) :
    (Matrix.diagonal fun x => (p x : ℂ)) ⊗ₘ (Matrix.diagonal fun y => (q y : ℂ)) =
      Matrix.diagonal fun z : Fin (d₁ * d₂) =>
        ((p (finProdFinEquiv.symm z).1 * q (finProdFinEquiv.symm z).2 : ℝ) : ℂ) := by
  ext z₁ z₂
  rw [matTensor_apply]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [Matrix.diagonal_apply_eq]
    push_cast; rfl
  · rw [Matrix.diagonal_apply_ne _ hz]
    have hne : finProdFinEquiv.symm z₁ ≠ finProdFinEquiv.symm z₂ :=
      fun h => hz (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm z₁).1 = (finProdFinEquiv.symm z₂).1
    · have h2 : (finProdFinEquiv.symm z₁).2 ≠ (finProdFinEquiv.symm z₂).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]

/-! ### Explicit Rational Full-Rank 6-Hypothesis Classical Task `(X_*, Y_*)` -/

/-- Rational target diagonal parameter `B = 2^{-1024}`. -/
def task6BRat : ℚ := 1 / (2 : ℚ) ^ 1024

/-- Rational target off-diagonal parameter `A = (1 - B) / 5`. -/
def task6ARat : ℚ := (1 - task6BRat) / 5

/-- Rational common star-state weight `S = A - B`. -/
def task6SRat : ℚ := task6ARat - task6BRat

/-- Rational distinguished satellite weight `a = 4 A - 3 B` (`S + a + 5 B = 1`). -/
def task6aRat : ℚ := 4 * task6ARat - 3 * task6BRat

/-- Real casts of `B, A, S, a` for quantum density-matrix parameters. -/
def task6B : ℝ := (task6BRat : ℝ)
def task6A : ℝ := (task6ARat : ℝ)
def task6S : ℝ := (task6SRat : ℝ)
def task6a : ℝ := (task6aRat : ℝ)

lemma task6B_eq : task6B = 1 / (2 : ℝ) ^ 1024 := by
  unfold task6B task6BRat; push_cast; rfl

lemma task6A_eq : task6A = (1 - task6B) / 5 := by
  unfold task6A task6B task6ARat; push_cast; rfl

lemma task6S_eq : task6S = task6A - task6B := by
  unfold task6S task6A task6B task6SRat; push_cast; rfl

lemma task6a_eq : task6a = 4 * task6A - 3 * task6B := by
  unfold task6a task6A task6B task6aRat; push_cast; rfl

lemma task6_params_bounds :
    0 < task6B ∧ task6B ≤ 1 / 64 ∧
    0 < task6A ∧ task6A < 1 ∧
    1 / 8 < task6S ∧ task6S < 1 ∧
    0 < task6a := by
  have hB_pos : 0 < task6B := by
    rw [task6B_eq]
    exact one_div_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) 1024)
  have hB_le : task6B ≤ 1 / 64 := by
    rw [task6B_eq]
    have h64 : (1 / 64 : ℝ) = 1 / (2 : ℝ) ^ 6 := by norm_num
    rw [h64]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 6 ≤ 1024))
  rw [task6a_eq, task6S_eq, task6A_eq]
  refine ⟨hB_pos, hB_le, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Key numerical rate-separation inequality `6^6 * A^5 * B < S^{192}` (`192 / 6 = 32`). -/
theorem fixedTask_numerical_separation :
    (6 : ℝ) ^ 6 * task6A ^ 5 * task6B < task6S ^ 192 := by
  obtain ⟨hB_pos, _, hA_pos, hA_lt1, hS_gt, _, _⟩ := task6_params_bounds
  have hA5_le1 : task6A ^ 5 ≤ 1 := pow_le_one₀ (le_of_lt hA_pos) (le_of_lt hA_lt1)
  have h6_le : (6 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 16 := by norm_num
  let p1008 : ℝ := (2 : ℝ) ^ 1008
  let p576 : ℝ := (2 : ℝ) ^ 576
  have hLHS_le : (6 : ℝ) ^ 6 * task6A ^ 5 * task6B ≤ 1 / p1008 := by
    calc (6 : ℝ) ^ 6 * task6A ^ 5 * task6B
        ≤ (2 : ℝ) ^ 16 * 1 * task6B := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hB_pos)
          exact mul_le_mul h6_le hA5_le1 (pow_nonneg (le_of_lt hA_pos) 5) (by positivity)
      _ = 1 / p1008 := by
          rw [task6B_eq]
          have hpow : (2 : ℝ) ^ 1024 = (2 : ℝ) ^ 16 * p1008 := by
            dsimp [p1008]; rw [← pow_add]
          rw [hpow]
          have h2_16_ne : (2 : ℝ) ^ 16 ≠ 0 := pow_ne_zero 16 (by norm_num)
          field_simp [h2_16_ne]
  have hmid_le : 1 / p1008 ≤ (1 / 8 : ℝ) ^ 192 := by
    have h8 : ((1 / 8 : ℝ) ^ 192) = 1 / p576 := by
      have h18 : (1 / 8 : ℝ) = 1 / (2 : ℝ) ^ 3 := by norm_num
      rw [h18, _root_.one_div_pow, ← pow_mul]
    rw [h8]
    exact one_div_le_one_div_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) 576)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 576 ≤ 1008))
  have hRHS_gt : (1 / 8 : ℝ) ^ 192 < task6S ^ 192 :=
    pow_lt_pow_left₀ hS_gt (by norm_num) (by decide : 192 ≠ 0)
  exact lt_of_le_of_lt (le_trans hLHS_le hmid_le) hRHS_gt

/-- Rational probability table of the fixed 6-hypothesis source `X_*` on `7` outcomes:
    outcome `0` has weight `S`, outcome `i.succ` has weight `a`, and `j.succ` (`j ≠ i`) has weight `B`. -/
def fixedTaskSourceProbRat (i : Fin 6) (x : Fin 7) : ℚ :=
  if x = 0 then task6SRat
  else if x = i.succ then task6aRat
  else task6BRat

def fixedTaskSourceProb (i : Fin 6) (x : Fin 7) : ℝ :=
  (fixedTaskSourceProbRat i x : ℝ)

/-- Rational probability table of the fixed 6-hypothesis target `Y_*` on `6` outcomes:
    outcome `i` has weight `B`, and `y ≠ i` has weight `A`. -/
def fixedTaskTargetProbRat (i : Fin 6) (y : Fin 6) : ℚ :=
  if y = i then task6BRat else task6ARat

def fixedTaskTargetProb (i : Fin 6) (y : Fin 6) : ℝ :=
  (fixedTaskTargetProbRat i y : ℝ)

/-- Fixed full-rank rational 6-hypothesis quantum source experiment `X_* : Experiment 6 7`. -/
def fixedTaskSource : Experiment 6 7 :=
  fun i => Matrix.diagonal fun x : Fin 7 => (fixedTaskSourceProb i x : ℂ)

/-- Fixed full-rank rational 6-hypothesis quantum target experiment `Y_* : Experiment 6 6`. -/
def fixedTaskTarget : Experiment 6 6 :=
  fun i => Matrix.diagonal fun y : Fin 6 => (fixedTaskTargetProb i y : ℂ)

lemma fixedTaskSourceProb_apply (i : Fin 6) (x : Fin 7) :
    fixedTaskSourceProb i x =
      if x = 0 then task6S else if x = i.succ then task6a else task6B := by
  unfold fixedTaskSourceProb fixedTaskSourceProbRat task6S task6a task6B
  split_ifs <;> rfl

lemma fixedTaskTargetProb_apply (i y : Fin 6) :
    fixedTaskTargetProb i y = if y = i then task6B else task6A := by
  unfold fixedTaskTargetProb fixedTaskTargetProbRat task6B task6A
  split_ifs <;> rfl

theorem isFaithfulExperiment_fixedTaskSource : IsFaithfulExperiment fixedTaskSource := by
  obtain ⟨hB_pos, _, _, _, hS_gt, _, ha_pos⟩ := task6_params_bounds
  have hS_pos : 0 < task6S := by linarith
  intro i
  apply isFaithfulState_real_diagonal
  · intro x
    rw [fixedTaskSourceProb_apply]
    split_ifs <;> assumption
  · simp_rw [fixedTaskSourceProb_apply]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj]
    have hsplit : ∀ l : Fin 6, (if l = i then task6a else task6B) =
        task6B + (if l = i then task6a - task6B else 0) := by
      intro l; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [Finset.sum_eq_single i (fun l _ hli => by simp [hli])
      (fun h => False.elim (h (Finset.mem_univ i)))]
    simp only [↓reduceIte]
    rw [task6S_eq, task6a_eq, task6A_eq]
    ring

theorem isFaithfulExperiment_fixedTaskTarget : IsFaithfulExperiment fixedTaskTarget := by
  obtain ⟨hB_pos, _, hA_pos, _, _, _, _⟩ := task6_params_bounds
  intro i
  apply isFaithfulState_real_diagonal
  · intro y
    rw [fixedTaskTargetProb_apply]
    split_ifs <;> assumption
  · simp_rw [fixedTaskTargetProb_apply]
    have hsplit : ∀ y : Fin 6, (if y = i then task6B else task6A) =
        task6A + (if y = i then task6B - task6A else 0) := by
      intro y; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [Finset.sum_eq_single i (fun y _ hyi => by simp [hyi])
      (fun h => False.elim (h (Finset.mem_univ i)))]
    simp only [↓reduceIte]
    rw [task6A_eq]
    ring

/-! ### Unassisted Asymptotic CPTP Rate Obstruction (`m / n < 1 / 32`) -/

/-- `n`-fold tensor-power probability distribution of `fixedTaskSource i` on `Fin (7 ^ n)`. -/
def sourcePowProb : (n : ℕ) → Fin 6 → Fin (7 ^ n) → ℝ
  | 0, _, _ => 1
  | n + 1, i, z =>
    sourcePowProb n i (finProdFinEquiv.symm z).1 *
      fixedTaskSourceProb i (finProdFinEquiv.symm z).2

/-- `m`-fold tensor-power probability distribution of `fixedTaskTarget i` on `Fin (6 ^ m)`. -/
def targetPowProb : (m : ℕ) → Fin 6 → Fin (6 ^ m) → ℝ
  | 0, _, _ => 1
  | m + 1, i, z =>
    targetPowProb m i (finProdFinEquiv.symm z).1 *
      fixedTaskTargetProb i (finProdFinEquiv.symm z).2

lemma expTensorPow_fixedTaskSource_eq (n : ℕ) (i : Fin 6) :
    expTensorPow fixedTaskSource n i =
      Matrix.diagonal fun z : Fin (7 ^ n) => ((sourcePowProb n i z : ℝ) : ℂ) := by
  induction n with
  | zero =>
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp [expTensorPow, matTensorPow, sourcePowProb]
  | succ n ih =>
    exact (congrArg (· ⊗ₘ fixedTaskSource i) ih).trans (matTensor_real_diagonal _ _)

lemma expTensorPow_fixedTaskTarget_eq (m : ℕ) (i : Fin 6) :
    expTensorPow fixedTaskTarget m i =
      Matrix.diagonal fun z : Fin (6 ^ m) => ((targetPowProb m i z : ℝ) : ℂ) := by
  induction m with
  | zero =>
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp [expTensorPow, matTensorPow, targetPowProb]
  | succ m ih =>
    exact (congrArg (· ⊗ₘ fixedTaskTarget i) ih).trans (matTensor_real_diagonal _ _)

lemma sourcePowProb_nonneg : ∀ (n : ℕ) (i : Fin 6) (z : Fin (7 ^ n)), 0 ≤ sourcePowProb n i z
  | 0, _, _ => by simp [sourcePowProb]
  | n + 1, i, z => by
    obtain ⟨hB_pos, _, _, _, hS_gt, _, ha_pos⟩ := task6_params_bounds
    have hx_nn : 0 ≤ fixedTaskSourceProb i (finProdFinEquiv.symm z).2 := by
      rw [fixedTaskSourceProb_apply]; split_ifs <;> linarith
    exact mul_nonneg (sourcePowProb_nonneg n i _) hx_nn

/-- Recursive index of the all-`0` star outcome `(0, 0, ..., 0)` in `Fin (7 ^ n)`. -/
def starIdxPow : (n : ℕ) → Fin (7 ^ n)
  | 0 => 0
  | n + 1 => finProdFinEquiv (starIdxPow n, 0)

lemma sourcePowProb_starIdxPow :
    ∀ (n : ℕ) (i : Fin 6), sourcePowProb n i (starIdxPow n) = task6S ^ n
  | 0, _ => by simp [sourcePowProb]
  | n + 1, i => by
    simp only [sourcePowProb, starIdxPow, Equiv.symm_apply_apply]
    rw [sourcePowProb_starIdxPow n i, fixedTaskSourceProb_apply]
    simp [pow_succ]

lemma prod_fixedTaskTargetProb_col (y : Fin 6) :
    (∏ i : Fin 6, fixedTaskTargetProb i y) = task6A ^ 5 * task6B := by
  simp_rw [fixedTaskTargetProb_apply]
  fin_cases y <;> (rw [Fin.prod_univ_six]; dsimp; ring)

lemma prod_targetPowProb_col :
    ∀ (m : ℕ) (z : Fin (6 ^ m)),
      (∏ i : Fin 6, targetPowProb m i z) = (task6A ^ 5 * task6B) ^ m
  | 0, _ => by simp [targetPowProb]
  | m + 1, z => by
    simp only [targetPowProb]
    rw [Finset.prod_mul_distrib, prod_targetPowProb_col m _, prod_fixedTaskTargetProb_col]
    exact (pow_succ _ m).symm

/-- **Theorem 4a (Unassisted Physical CPTP Rate Bound `< 1 / 32`)**:
    For all blocklengths `n ≥ 1` and `m : ℕ`, if `X_*^{⊗ n}` is convertible to `Y_*^{⊗ m}` by a
    common physical CPTP channel, then `m / n < 1 / 32`. -/
theorem fixedTask_unassisted_rate_lt_inv32 {n m : ℕ} (hn : 0 < n)
    (hconv : ExactConvertible (expTensorPow fixedTaskSource n) (expTensorPow fixedTaskTarget m)) :
    (m : ℝ) / (n : ℝ) < 1 / 32 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨hB_pos, _, hA_pos, _, hS_gt, hS_lt1, _⟩ := task6_params_bounds
    have hS_pos : 0 < task6S := by linarith
    rcases hconv with ⟨Φ, hΦ⟩
    -- Pure corner state `ρ_* = |0^{⊗ n}⟩⟨0^{⊗ n}|`
    let p_star : Fin (7 ^ n) → ℝ := fun z => if z = starIdxPow n then 1 else 0
    let ρ_star : Matrix (Fin (7 ^ n)) (Fin (7 ^ n)) ℂ :=
      Matrix.diagonal fun z => (p_star z : ℂ)
    have hρ_dens : IsDensityMatrix ρ_star := by
      refine ⟨isPSD_real_diagonal p_star (fun z => by dsimp [p_star]; split_ifs <;> norm_num), ?_⟩
      simp only [ρ_star, p_star, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single (starIdxPow n)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hloew : ∀ i : Fin 6,
        ((task6S ^ n : ℝ) : ℂ) • ρ_star ≼ₗ expTensorPow fixedTaskSource n i := by
      intro i
      rw [LoewnerLE, expTensorPow_fixedTaskSource_eq]
      have hdiff :
          (Matrix.diagonal fun z : Fin (7 ^ n) => ((sourcePowProb n i z : ℝ) : ℂ)) -
            ((task6S ^ n : ℝ) : ℂ) • ρ_star =
          Matrix.diagonal fun z : Fin (7 ^ n) =>
            ((sourcePowProb n i z - task6S ^ n * p_star z : ℝ) : ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            ρ_star, smul_eq_mul]
          push_cast; rfl
        · simp [ρ_star, Matrix.diagonal_apply_ne _ hab]
      rw [hdiff]
      apply isPSD_real_diagonal
      intro z
      dsimp only [p_star]
      by_cases hz : z = starIdxPow n
      · subst hz
        simp [sourcePowProb_starIdxPow]
      · simp [hz, sourcePowProb_nonneg]
    let σ := Φ.apply ρ_star
    have hσ_dens : IsDensityMatrix σ := Φ.map_density hρ_dens
    have hσ_nn : ∀ z : Fin (6 ^ m), 0 ≤ (σ z z).re :=
      fun z => hσ_dens.1.diag_re_nonneg z
    have hσ_sum : (∑ z : Fin (6 ^ m), (σ z z).re) = 1 := by
      have htr := congrArg Complex.re hσ_dens.2
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr
    have hdom : ∀ (i : Fin 6) (z : Fin (6 ^ m)),
        task6S ^ n * (σ z z).re ≤ targetPowProb m i z := by
      intro i z
      have hm_loew := Φ.map_loewner (hloew i)
      rw [Φ.apply_smul, hΦ i, expTensorPow_fixedTaskTarget_eq] at hm_loew
      have hdiag := hm_loew.diag_re_nonneg z
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hdiag
      linarith only [hdiag]
    have hAB_pos : 0 < task6A ^ 5 * task6B := mul_pos (pow_pos hA_pos 5) hB_pos
    let M : ℝ := Real.exp ((m : ℝ) * Real.log (task6A ^ 5 * task6B) / 6)
    have hM_pos : 0 < M := Real.exp_pos _
    have hM_pow6 : M ^ 6 = (task6A ^ 5 * task6B) ^ m := by
      dsimp only [M]
      rw [← Real.exp_nat_mul]
      have hexp_arg : (6 : ℕ) * ((m : ℝ) * Real.log (task6A ^ 5 * task6B) / 6) =
          Real.log ((task6A ^ 5 * task6B) ^ m) := by
        rw [Real.log_pow]; push_cast; ring
      rw [hexp_arg, Real.exp_log (pow_pos hAB_pos m)]
    have hpt_le_M : ∀ z : Fin (6 ^ m), task6S ^ n * (σ z z).re ≤ M := by
      intro z
      have hprod_le : (task6S ^ n * (σ z z).re) ^ 6 ≤ M ^ 6 := by
        rw [hM_pow6, ← prod_targetPowProb_col m z, Fin.prod_univ_six]
        let u : ℝ := task6S ^ n * (σ z z).re
        change u ^ 6 ≤ _
        have hu_nn : 0 ≤ u :=
          mul_nonneg (pow_nonneg (le_of_lt hS_pos) n) (hσ_nn z)
        have h01 : u ^ 2 ≤
            targetPowProb m 0 z * targetPowProb m 1 z := by
          rw [sq]; exact mul_le_mul (hdom 0 z) (hdom 1 z) hu_nn (le_trans hu_nn (hdom 0 z))
        have h012 : u ^ 3 ≤
            targetPowProb m 0 z * targetPowProb m 1 z * targetPowProb m 2 z := by
          rw [pow_succ u 2]; exact mul_le_mul h01 (hdom 2 z) hu_nn (le_trans (pow_nonneg hu_nn 2) h01)
        have h0123 : u ^ 4 ≤
            targetPowProb m 0 z * targetPowProb m 1 z * targetPowProb m 2 z *
              targetPowProb m 3 z := by
          rw [pow_succ u 3]; exact mul_le_mul h012 (hdom 3 z) hu_nn (le_trans (pow_nonneg hu_nn 3) h012)
        have h01234 : u ^ 5 ≤
            targetPowProb m 0 z * targetPowProb m 1 z * targetPowProb m 2 z *
              targetPowProb m 3 z * targetPowProb m 4 z := by
          rw [pow_succ u 4]; exact mul_le_mul h0123 (hdom 4 z) hu_nn (le_trans (pow_nonneg hu_nn 4) h0123)
        rw [pow_succ u 5]
        exact mul_le_mul h01234 (hdom 5 z) hu_nn (le_trans (pow_nonneg hu_nn 5) h01234)
      by_contra hgt
      push Not at hgt
      have hpow_gt : M ^ 6 < (task6S ^ n * (σ z z).re) ^ 6 :=
        pow_lt_pow_left₀ hgt (le_of_lt hM_pos) (by decide : 6 ≠ 0)
      linarith only [hprod_le, hpow_gt]
    have hsum_le : task6S ^ n ≤ ((6 : ℝ) ^ m) * M := by
      calc task6S ^ n
          = task6S ^ n * (∑ z : Fin (6 ^ m), (σ z z).re) := by rw [hσ_sum, mul_one]
        _ = ∑ z : Fin (6 ^ m), (task6S ^ n * (σ z z).re) := Finset.mul_sum _ _ _
        _ ≤ ∑ _z : Fin (6 ^ m), M := Finset.sum_le_sum fun z _ => hpt_le_M z
        _ = ((6 : ℝ) ^ m) * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow6_le : task6S ^ (6 * n) < task6S ^ (192 * m) := by
      have h1 : (task6S ^ n) ^ 6 ≤ (((6 : ℝ) ^ m) * M) ^ 6 :=
        pow_le_pow_left₀ (pow_nonneg (le_of_lt hS_pos) n) hsum_le 6
      have h2 : (((6 : ℝ) ^ m) * M) ^ 6 = ((6 : ℝ) ^ 6 * task6A ^ 5 * task6B) ^ m := by
        rw [mul_pow, hM_pow6, ← pow_mul, mul_comm m 6, pow_mul]
        rw [← mul_pow, mul_assoc]
      have h3 : ((6 : ℝ) ^ 6 * task6A ^ 5 * task6B) ^ m < (task6S ^ 192) ^ m :=
        pow_lt_pow_left₀ fixedTask_numerical_separation (by positivity) hm0
      calc task6S ^ (6 * n)
          = (task6S ^ n) ^ 6 := by rw [← pow_mul, mul_comm]
        _ ≤ (((6 : ℝ) ^ m) * M) ^ 6 := h1
        _ = ((6 : ℝ) ^ 6 * task6A ^ 5 * task6B) ^ m := h2
        _ < (task6S ^ 192) ^ m := h3
        _ = task6S ^ (192 * m) := by rw [← pow_mul]
    have hmn_lt : 192 * m < 6 * n := by
      by_contra hge
      push Not at hge
      have hpow_ge : task6S ^ (192 * m) ≤ task6S ^ (6 * n) :=
        pow_le_pow_of_le_one (le_of_lt hS_pos) (le_of_lt hS_lt1) hge
      linarith only [hpow6_le, hpow_ge]
    have hmn_real : (32 : ℝ) * (m : ℝ) < (n : ℝ) := by
      have hnat : 32 * m < n := by omega
      exact_mod_cast hnat
    rw [div_lt_iff₀ hn_pos]
    linarith only [hmn_real]

/-! ### Proper 5-Hypothesis & Single-Shot Catalytic Exact CPTP Convertibility (`≥ 1`) -/

/-- Entry function of the column-stochastic Markov transition matrix `W_k` (`Fin 7 → Fin 6`)
    achieving exact single-shot conversion `X_{*, i} ↦ Y_{*, i}` on all `5` hypotheses `i ≠ k`. -/
def properSubsetMarkovFun (k y : Fin 6) (x : Fin 7) : ℝ :=
  if x = 0 then (if y = k then 1 else 0)
  else if x = k.succ then (if y = k then 1 else 0)
  else if y ≠ k ∧ x ≠ y.succ then (1 / 4 : ℝ)
  else 0

/-- Column-stochastic Markov transition matrix `W_k` (`Fin 7 → Fin 6`). -/
def properSubsetMarkov (k : Fin 6) : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of (properSubsetMarkovFun k)

private lemma sum_fin6_quarter_ne_pair {a b : Fin 6} (hab : a ≠ b) :
    (∑ z : Fin 6, if z ≠ a ∧ z ≠ b then (1 / 4 : ℝ) else 0) = 1 := by
  fin_cases a <;> fin_cases b
  all_goals try exact False.elim (hab rfl)
  all_goals norm_num [Fin.sum_univ_six]

lemma properSubsetMarkovFun_nonneg (k y : Fin 6) (x : Fin 7) :
    0 ≤ properSubsetMarkovFun k y x := by
  unfold properSubsetMarkovFun
  split_ifs <;> norm_num

lemma properSubsetMarkov_nonneg (k y : Fin 6) (x : Fin 7) :
    0 ≤ properSubsetMarkov k y x :=
  properSubsetMarkovFun_nonneg k y x

lemma properSubsetMarkovFun_col_sum (k : Fin 6) (x : Fin 7) :
    (∑ y : Fin 6, properSubsetMarkovFun k y x) = 1 := by
  cases x using Fin.cases with
  | zero =>
    simp [properSubsetMarkovFun]
  | succ l =>
    by_cases hlk : l = k
    · subst hlk
      simp [properSubsetMarkovFun, Fin.succ_ne_zero]
    · have hne_succ : l.succ ≠ k.succ := fun h => hlk (Fin.succ_inj.mp h)
      have hterm : ∀ y : Fin 6, properSubsetMarkovFun k y l.succ =
          if y ≠ k ∧ y ≠ l then (1 / 4 : ℝ) else 0 := by
        intro y
        unfold properSubsetMarkovFun
        simp only [Fin.succ_ne_zero, hne_succ, ↓reduceIte, ne_eq, Fin.succ_inj]
        by_cases hyk : y = k <;> by_cases hyl : y = l <;> simp [hyk, hyl, Ne.symm]
      simp_rw [hterm]
      exact sum_fin6_quarter_ne_pair (Ne.symm hlk)

lemma properSubsetMarkov_col_sum (k : Fin 6) (x : Fin 7) :
    (∑ y : Fin 6, properSubsetMarkov k y x) = 1 :=
  properSubsetMarkovFun_col_sum k x

lemma properSubsetMarkovFun_mul_sourceProb {k i : Fin 6} (hik : i ≠ k) (y : Fin 6) :
    (∑ x : Fin 7, properSubsetMarkovFun k y x * fixedTaskSourceProb i x) =
      fixedTaskTargetProb i y := by
  rw [Fin.sum_univ_succ, fixedTaskTargetProb_apply]
  have h0 : properSubsetMarkovFun k y 0 * fixedTaskSourceProb i 0 =
      if y = k then task6S else 0 := by
    simp [properSubsetMarkovFun, fixedTaskSourceProb_apply]
  rw [h0]
  by_cases hyk : y = k
  · subst hyk
    have hyi : y ≠ i := Ne.symm hik
    simp only [↓reduceIte, hyi]
    have hsucc : ∀ l : Fin 6,
        properSubsetMarkovFun y y l.succ * fixedTaskSourceProb i l.succ =
          if l = y then task6B else 0 := by
      intro l
      unfold properSubsetMarkovFun
      rw [fixedTaskSourceProb_apply]
      simp only [Fin.succ_ne_zero, Fin.succ_inj, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      by_cases hly : l = y
      · subst hly; simp [Ne.symm hik]
      · simp [hly]
    simp_rw [hsucc]
    rw [Finset.sum_eq_single y (fun l _ hly => by simp [hly])
      (fun h => False.elim (h (Finset.mem_univ y)))]
    simp only [↓reduceIte]
    rw [task6S_eq]; ring
  · simp only [hyk, ↓reduceIte, zero_add]
    have hsucc : ∀ l : Fin 6,
        properSubsetMarkovFun k y l.succ * fixedTaskSourceProb i l.succ =
          (if l ≠ k ∧ l ≠ y then (1 / 4 : ℝ) else 0) * task6B +
          (if l = i ∧ l ≠ k ∧ l ≠ y then (1 / 4 : ℝ) * (task6a - task6B) else 0) := by
      intro l
      unfold properSubsetMarkovFun
      rw [fixedTaskSourceProb_apply]
      simp only [Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, ne_eq]
      by_cases hlk : l = k
      · subst hlk; simp [hyk]
      · by_cases hly : l = y
        · subst hly; simp [hlk]
        · by_cases hli : l = i
          · subst hli; simp [hlk, hly, hyk]; ring
          · simp [hlk, hly, hli, hyk]
    simp_rw [hsucc, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_fin6_quarter_ne_pair (Ne.symm hyk), one_mul]
    rw [Finset.sum_eq_single i
      (fun l _ hli => by simp [hli])
      (fun h => False.elim (h (Finset.mem_univ i)))]
    by_cases hyi : y = i
    · subst hyi
      simp
    · have hiy : i ≠ y := Ne.symm hyi
      simp only [ne_eq, hik, hiy, hyi, not_false_eq_true, and_self, ↓reduceIte]
      rw [task6a_eq]; ring

/-- **Theorem 4b (Proper 5-Hypothesis Single-Shot Exact CPTP Convertibility `≥ 1`)**:
    For every omitted hypothesis `k ∈ Fin 6`, there exists a single physical CPTP channel
    mapping `fixedTaskSource i` to `fixedTaskTarget i` simultaneously for all `i ≠ k`. -/
theorem fixedTask_properSubset_single_shot_cptp (k : Fin 6) :
    ∃ Φ : CPTPMap 7 6, ∀ i : Fin 6, i ≠ k → Φ.apply (fixedTaskSource i) = fixedTaskTarget i := by
  refine ⟨classicalCPTP (properSubsetMarkov k)
    (properSubsetMarkov_nonneg k) (properSubsetMarkov_col_sum k), fun i hik => ?_⟩
  unfold fixedTaskSource fixedTaskTarget
  rw [classicalCPTP_apply_diagonal]
  ext y₁ y₂
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [Matrix.diagonal_apply_eq]
    exact congrArg Complex.ofReal (properSubsetMarkovFun_mul_sourceProb hik y₁)
  · simp [Matrix.diagonal_apply_ne _ hy]

/-- Joint controlled Markov transition matrix on `Fin (7 * 6) → Fin (6 * 6)` reading the
    missing-one classical catalyst register `k ∈ Fin 6`, applying `properSubsetMarkovFun k`
    to the system register, and returning the catalyst register untouched. -/
def jointCatalyticMarkov : Matrix (Fin (6 * 6)) (Fin (7 * 6)) ℝ :=
  Matrix.of fun z_out z_in =>
    let y := (finProdFinEquiv.symm z_out).1
    let k_out := (finProdFinEquiv.symm z_out).2
    let x := (finProdFinEquiv.symm z_in).1
    let k_in := (finProdFinEquiv.symm z_in).2
    if k_out = k_in then properSubsetMarkovFun k_in y x else 0

/-- **Theorem 4c (Single-Shot Exact Catalytic CPTP Convertibility `≥ 1` After Full-Block Breakdown)**:
    `fixedTaskSource` is single-shot (`1 → 1`) catalytically convertible to `fixedTaskTarget`
    using the pairwise non-orthogonal missing-one catalyst `missingOneMarkerExp 6`. -/
theorem fixedTask_catalyticConvertible :
    CatalyticConvertibleWith fixedTaskSource fixedTaskTarget (missingOneMarkerExp 6) ∧
    CatalyticConvertible fixedTaskSource fixedTaskTarget := by
  have hnn : ∀ z_out z_in, 0 ≤ jointCatalyticMarkov z_out z_in := by
    intro z_out z_in
    unfold jointCatalyticMarkov
    dsimp only [Matrix.of_apply]
    split_ifs
    · exact properSubsetMarkovFun_nonneg _ _ _
    · norm_num
  have hcol : ∀ z_in : Fin (7 * 6), ∑ z_out : Fin (6 * 6), jointCatalyticMarkov z_out z_in = 1 := by
    intro z_in
    calc ∑ z_out : Fin (6 * 6), jointCatalyticMarkov z_out z_in
        = ∑ y : Fin 6, ∑ k_out : Fin 6,
            (if k_out = (finProdFinEquiv.symm z_in).2
             then properSubsetMarkovFun (finProdFinEquiv.symm z_in).2 y (finProdFinEquiv.symm z_in).1
             else 0) := by
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k_out _ => ?_
          simp [jointCatalyticMarkov]
      _ = ∑ y : Fin 6,
            properSubsetMarkovFun (finProdFinEquiv.symm z_in).2 y (finProdFinEquiv.symm z_in).1 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (finProdFinEquiv.symm z_in).2]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro h; exact False.elim (h (Finset.mem_univ _))
      _ = 1 := properSubsetMarkovFun_col_sum _ _
  have hcat_with : CatalyticConvertibleWith fixedTaskSource fixedTaskTarget (missingOneMarkerExp 6) := by
    refine ⟨classicalCPTP jointCatalyticMarkov hnn hcol, fun i => ?_⟩
    change (classicalCPTP jointCatalyticMarkov hnn hcol).apply
        (fixedTaskSource i ⊗ₘ missingOneMarkerExp 6 i) =
      fixedTaskTarget i ⊗ₘ missingOneMarkerExp 6 i
    unfold fixedTaskSource fixedTaskTarget missingOneMarkerExp
    rw [matTensor_real_diagonal, matTensor_real_diagonal, classicalCPTP_apply_diagonal]
    ext z₁ z₂
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [Matrix.diagonal_apply_eq]
      congr 1
      let y := (finProdFinEquiv.symm z₁).1
      let k₀ := (finProdFinEquiv.symm z₁).2
      calc (∑ z_in : Fin (7 * 6),
              jointCatalyticMarkov z₁ z_in *
                (fixedTaskSourceProb i (finProdFinEquiv.symm z_in).1 *
                  missingOneMarkerWeight 6 i (finProdFinEquiv.symm z_in).2))
          = ∑ x : Fin 7, ∑ k_in : Fin 6,
              (if k₀ = k_in then properSubsetMarkovFun k_in y x else 0) *
                (fixedTaskSourceProb i x * missingOneMarkerWeight 6 i k_in) := by
            rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k_in _ => ?_
            simp [jointCatalyticMarkov, y, k₀]
        _ = ∑ x : Fin 7,
              (properSubsetMarkovFun k₀ y x * fixedTaskSourceProb i x) *
                missingOneMarkerWeight 6 i k₀ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single k₀]
            · simp; ring
            · intro k' _ hk'; simp [hk'.symm]
            · intro h; exact False.elim (h (Finset.mem_univ k₀))
        _ = (∑ x : Fin 7, properSubsetMarkovFun k₀ y x * fixedTaskSourceProb i x) *
              missingOneMarkerWeight 6 i k₀ := (Finset.sum_mul _ _ _).symm
        _ = fixedTaskTargetProb i y * missingOneMarkerWeight 6 i k₀ := by
            by_cases hk₀ : k₀ = i
            · have hw0 : missingOneMarkerWeight 6 i k₀ = 0 := by
                simp [missingOneMarkerWeight, hk₀]
              rw [hw0, mul_zero, mul_zero]
            · rw [properSubsetMarkovFun_mul_sourceProb (Ne.symm hk₀) y]
    · simp [Matrix.diagonal_apply_ne _ hz]
  exact ⟨hcat_with, ⟨6, missingOneMarkerExp 6,
    isPairwiseNonOrthogonal_missingOneMarkerExp (by decide : 3 ≤ 6), hcat_with⟩⟩

/-! ### Packaging the Computability Reduction to Mihailova's `F_2 × F_2` Subgroup Membership Problem -/

/-- Finitely generated subgroup of `F_2 × F_2` generated by `s` word-pairs `genWords`. -/
def f2ProdSubgroup {s : ℕ} (genWords : Fin s → FreeGroup Bool × FreeGroup Bool) :
    Subgroup (FreeGroup Bool × FreeGroup Bool) :=
  Subgroup.closure (Set.range genWords)

/-- Fixed-dimension (`D(s) = 144 * s + 10`) 6-hypothesis quantum experiment `L(w)`
    associated to a generator tuple `genWords` and an input word-pair `w ∈ F_2 × F_2`. -/
def catalystOfF2ProdWord {s : ℕ} (hs : 1 ≤ s)
    (genWords : Fin s → FreeGroup Bool × FreeGroup Bool)
    (w : FreeGroup Bool × FreeGroup Bool) :
    Experiment 6 (144 * s + 10) :=
  sixBlockExp hs (fun j => f2ProdToSO6Real (genWords j)) (f2ProdToSO6Real w)

/-- Universal 6-hypothesis catalytic spanning equivalence against the trivial 1D experiment
    across all finite-dimensional pairwise non-orthogonal auxiliary catalysts `J`. -/
def UniversalAuxSpanningEquiv {d : ℕ} (L : Experiment 6 d) : Prop :=
  ∀ (d_J : ℕ) (J : Experiment 6 d_J), IsPairwiseNonOrthogonal J →
    (HasSpanningWord (L ⊗ₑ J) ↔ HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J))

/-- Universal 6-hypothesis active-subset equivalence against the trivial 1D experiment
    across all finite-dimensional auxiliary catalysts `J`. -/
def UniversalAuxActiveSubsetEquiv {d : ℕ} (L : Experiment 6 d) : Prop :=
  ∀ (d_J : ℕ) (J : Experiment 6 d_J) (S : Finset (Fin 6)),
    HasSubsetSpanningWord (L ⊗ₑ J) S ↔ HasSubsetSpanningWord (trivialOneDimExp 6 ⊗ₑ J) S

lemma f2ProdSubgroup_mem_iff_so6Real {s : ℕ}
    (genWords : Fin s → FreeGroup Bool × FreeGroup Bool)
    (w : FreeGroup Bool × FreeGroup Bool) :
    w ∈ f2ProdSubgroup genWords ↔
      f2ProdToSO6Real w ∈
        Subgroup.closure (Set.range fun j => f2ProdToSO6Real (genWords j)) := by
  unfold f2ProdSubgroup
  rw [subgroup_mem_closure_iff_of_injective f2ProdToSO6Real f2ProdToSO6Real_injective,
    ← Set.range_comp]
  rfl

/-- Exact bi-directional equivalence between universal 6-hypothesis auxiliary-catalyst
    equivalence of `catalystOfF2ProdWord hs genWords w` and non-membership `w ∉ H` in `F_2 × F_2`. -/
theorem catalystOfF2ProdWord_universalEquiv_iff_notMem {s : ℕ} (hs : 1 ≤ s)
    (genWords : Fin s → FreeGroup Bool × FreeGroup Bool)
    (w : FreeGroup Bool × FreeGroup Bool) :
    (UniversalAuxSpanningEquiv (catalystOfF2ProdWord hs genWords w) ↔
      w ∉ f2ProdSubgroup genWords) ∧
    (UniversalAuxActiveSubsetEquiv (catalystOfF2ProdWord hs genWords w) ↔
      w ∉ f2ProdSubgroup genWords) := by
  have hmem_iff := f2ProdSubgroup_mem_iff_so6Real genWords w
  have hspan_iff :
      UniversalAuxSpanningEquiv (catalystOfF2ProdWord hs genWords w) ↔
        w ∉ f2ProdSubgroup genWords := by
    constructor
    · intro hequiv hmem
      have hT_mem := hmem_iff.mp hmem
      obtain ⟨d_J, J, hJ_no, _, hKJ_span, hnot_LJ⟩ :=
        exists_separating_aux_catalyst_of_mem hs
          (fun j => f2ProdToSO6Real (genWords j)) hT_mem
      exact hnot_LJ ((hequiv d_J J hJ_no).mpr hKJ_span)
    · intro hnot d_J J _
      have hT_not : f2ProdToSO6Real w ∉
          Subgroup.closure (Set.range fun j => f2ProdToSO6Real (genWords j)) :=
        mt hmem_iff.mpr hnot
      exact (sixBlockExp_indistinguishable_of_notMem hs
        (fun j => f2ProdToSO6Real (genWords j)) hT_not J).2.2
  have hsub_iff :
      UniversalAuxActiveSubsetEquiv (catalystOfF2ProdWord hs genWords w) ↔
        w ∉ f2ProdSubgroup genWords := by
    constructor
    · intro hsub hmem
      apply hspan_iff.mp ?_ hmem
      intro d_J J _
      have huniv := hsub d_J J Finset.univ
      have hconv : ∀ {d' : ℕ} (M : Experiment 6 d'),
          HasSubsetSpanningWord M Finset.univ ↔ HasSpanningWord M := by
        intro d' M
        simp [HasSubsetSpanningWord, HasSpanningWord, IsSpanningWord]
      rwa [hconv, hconv] at huniv
    · intro hnot d_J J S
      have hT_not : f2ProdToSO6Real w ∉
          Subgroup.closure (Set.range fun j => f2ProdToSO6Real (genWords j)) :=
        mt hmem_iff.mpr hnot
      exact (sixBlockExp_indistinguishable_of_notMem hs
        (fun j => f2ProdToSO6Real (genWords j)) hT_not J).2.1 S
  exact ⟨hspan_iff, hsub_iff⟩

/-- **Pillar III Master Theorem: Six-Hypothesis Universal Quantum Catalytic Comparison
    Undecidability Reduction**:
    For every finitely generated subgroup `H = f2ProdSubgroup genWords ≤ F_2 × F_2` (`s ≥ 1`),
    the fixed-dimension (`D(s) = 144 * s + 10`) 6-hypothesis quantum experiment family
    `L(w) = catalystOfF2ProdWord hs genWords w` and the fixed rational full-rank classical task
    `(fixedTaskSource, fixedTaskTarget)` satisfy:
    1. **Single-Use Non-Gain & Pairwise Non-Orthogonality**: Every `L(w)` is pairwise non-orthogonal
       and admits the universal non-zero 6-color spanning word `[0, 5, 1, 2, 3, 4]`;
    2. **`w ∉ H` Complete Universal Indistinguishability**: All finite label words of `L(w)` are
       non-zero, and `L(w) ⊗ₑ J` has identical non-zero words, active subsets, and full-spanning
       status as `trivialOneDimExp 6 ⊗ₑ J` for every finite-dimensional auxiliary `J`;
    3. **`w ∈ H` Synergistic Full-Spanning Breakdown & Fixed-Task `> 32×` Rate Separation**:
       There exists an explicit pairwise non-orthogonal straight-line path auxiliary `J` with
       `HasSpanningWord J` and `HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J)` while
       `¬ HasSpanningWord (L(w) ⊗ₑ J)`; simultaneously, `(fixedTaskSource, fixedTaskTarget)` is
       faithful, satisfies `6^6 * task6A^5 * task6B < task6S^192`, has unassisted CPTP conversion
       rate strictly `< 1 / 32`, and achieves single-shot (`≥ 1`) exact CPTP convertibility on every
       5-hypothesis proper subset as well as with `missingOneMarkerExp 6`;
    4. **Algorithmic Decision Reduction to Mihailova's Subgroup Membership Problem**:
       Composing ANY Boolean decider `decideUniversalEquiv : SOGroup 6 ℚ → Bool` for the promised
       6-hypothesis universal catalytic equivalence predicate with the computable faithful rational
       word homomorphism `f2ProdToSO6 : FreeGroup Bool × FreeGroup Bool →* SOGroup 6 ℚ` yields an
       exact decision procedure `(fun w => !(decideUniversalEquiv (f2ProdToSO6 w)))` for
       `w ∈ f2ProdSubgroup genWords` in `F_2 × F_2`. -/
theorem six_hyp_universal_catalysis_undecidability_reduction {s : ℕ} (hs : 1 ≤ s)
    (genWords : Fin s → FreeGroup Bool × FreeGroup Bool) :
    (∀ w : FreeGroup Bool × FreeGroup Bool,
      IsPairwiseNonOrthogonal (catalystOfF2ProdWord hs genWords w) ∧
      IsSpanningWord ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ∧
      matWordProd (catalystOfF2ProdWord hs genWords w) ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ≠ 0 ∧
      HasSpanningWord (catalystOfF2ProdWord hs genWords w)) ∧
    (∀ w : FreeGroup Bool × FreeGroup Bool,
      w ∉ f2ProdSubgroup genWords →
        (∀ u : List (Fin 6), matWordProd (catalystOfF2ProdWord hs genWords w) u ≠ 0) ∧
        UniversalAuxActiveSubsetEquiv (catalystOfF2ProdWord hs genWords w) ∧
        UniversalAuxSpanningEquiv (catalystOfF2ProdWord hs genWords w)) ∧
    (∀ w : FreeGroup Bool × FreeGroup Bool,
      w ∈ f2ProdSubgroup genWords →
        ∃ (d_J : ℕ) (J : Experiment 6 d_J),
          IsPairwiseNonOrthogonal J ∧
          HasSpanningWord J ∧
          HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J) ∧
          ¬ HasSpanningWord (catalystOfF2ProdWord hs genWords w ⊗ₑ J)) ∧
    (IsFaithfulExperiment fixedTaskSource ∧
      IsFaithfulExperiment fixedTaskTarget ∧
      (6 : ℝ) ^ 6 * task6A ^ 5 * task6B < task6S ^ 192 ∧
      (∀ {n m : ℕ}, 0 < n →
        ExactConvertible (expTensorPow fixedTaskSource n) (expTensorPow fixedTaskTarget m) →
          (m : ℝ) / (n : ℝ) < 1 / 32) ∧
      (∀ k : Fin 6, ∃ Φ : CPTPMap 7 6,
        ∀ i : Fin 6, i ≠ k → Φ.apply (fixedTaskSource i) = fixedTaskTarget i) ∧
      CatalyticConvertible fixedTaskSource fixedTaskTarget) ∧
    (∀ (decideUniversalEquiv : SOGroup 6 ℚ → Bool),
      (∀ T_q : SOGroup 6 ℚ,
        decideUniversalEquiv T_q = true ↔
          UniversalAuxSpanningEquiv
            (sixBlockExp hs (fun j => f2ProdToSO6Real (genWords j))
              (SOGroup.ratToReal T_q))) →
      ∀ w : FreeGroup Bool × FreeGroup Bool,
        ((!(decideUniversalEquiv (f2ProdToSO6 w))) = true) ↔
          w ∈ f2ProdSubgroup genWords) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨hsp, hne, hhas⟩ :=
      sixBlockExp_universal_spanning_word hs
        (fun j => f2ProdToSO6Real (genWords j)) (f2ProdToSO6Real w)
    exact ⟨isPairwiseNonOrthogonal_sixBlockExp hs _ _, hsp, hne, hhas⟩
  · intro w hnot
    have hT_not : f2ProdToSO6Real w ∉
        Subgroup.closure (Set.range fun j => f2ProdToSO6Real (genWords j)) :=
      mt (f2ProdSubgroup_mem_iff_so6Real genWords w).mpr hnot
    refine ⟨matWordProd_sixBlockExp_ne_zero_of_notMem hs _ hT_not,
      (catalystOfF2ProdWord_universalEquiv_iff_notMem hs genWords w).2.mpr hnot,
      (catalystOfF2ProdWord_universalEquiv_iff_notMem hs genWords w).1.mpr hnot⟩
  · intro w hmem
    have hT_mem := (f2ProdSubgroup_mem_iff_so6Real genWords w).mp hmem
    exact exists_separating_aux_catalyst_of_mem hs
      (fun j => f2ProdToSO6Real (genWords j)) hT_mem
  · exact ⟨isFaithfulExperiment_fixedTaskSource,
      isFaithfulExperiment_fixedTaskTarget,
      fixedTask_numerical_separation,
      fun hn hconv => fixedTask_unassisted_rate_lt_inv32 hn hconv,
      fixedTask_properSubset_single_shot_cptp,
      fixedTask_catalyticConvertible.2⟩
  · intro decideUniversalEquiv hspec w
    have heq_exp :
        sixBlockExp hs (fun j => f2ProdToSO6Real (genWords j))
          (SOGroup.ratToReal (f2ProdToSO6 w)) =
        catalystOfF2ProdWord hs genWords w := rfl
    have hdec := hspec (f2ProdToSO6 w)
    rw [heq_exp, (catalystOfF2ProdWord_universalEquiv_iff_notMem hs genWords w).1] at hdec
    cases hval : decideUniversalEquiv (f2ProdToSO6 w)
    · simp only [Bool.not_false, true_iff]
      by_contra hnot
      exact Bool.false_ne_true (hval.symm.trans (hdec.mpr hnot))
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      exact hdec.mp hval

end MultiHypCatalysis
