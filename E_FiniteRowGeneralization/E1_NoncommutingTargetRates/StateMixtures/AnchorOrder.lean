import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

noncomputable section
namespace StateMixtures
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

abbrev HermSpace (I : Type) := Matrix I I ℂ
variable {I : Type}

/-- A two-outcome experiment and the associated exterior block of a positive map. -/
def basisState (b : Bool) : HermSpace Bool :=
  diagonal fun i => if i = b then 1 else 0

def coinState (q : ℝ) : HermSpace Bool :=
  (1-q) • basisState false + q • basisState true

def outerBlock (T : HermSpace (Bool × I)) : HermSpace I :=
  T.submatrix (Prod.mk true) (Prod.mk true)

def transfer (F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I))
    (b : Bool) (A : HermSpace I) : HermSpace I :=
  outerBlock (F (basisState b ⊗ₖ A))

theorem transfer_hom (F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I))
    (b : Bool) (c : ℝ) (A : HermSpace I) :
    transfer F b (c • A) = c • transfer F b A := by
  simp only [transfer,kronecker_smul,map_smul,outerBlock,submatrix_smul,Pi.smul_apply]

theorem transfer_mono {F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I)}
    (hf : Monotone F) (b : Bool) : Monotone (transfer F b) := by
  intro A B h
  have hb : (basisState b).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i = b then 1 else 0
    split <;> simp
  have hsub : basisState b ⊗ₖ (B - A) = basisState b ⊗ₖ B - basisState b ⊗ₖ A := by
    ext ⟨i,j⟩ ⟨u,v⟩
    exact mul_sub (basisState b i u) (B j v) (A j v)
  have he := hb.kronecker (Matrix.le_iff.mp h)
  rw [hsub] at he
  exact Matrix.le_iff.mpr ((Matrix.le_iff.mp (hf (Matrix.le_iff.mpr he))).submatrix (Prod.mk true))

theorem transfer_zero {F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I)}
    (hf : Monotone F) {A C : HermSpace I} (ha : A.PosSemidef)
    (hc : ∃ c : ℝ, A ≤ c • C)
    (hz : F (basisState false ⊗ₖ C) = basisState false ⊗ₖ C) :
    transfer F false A = 0 := by
  have ht := transfer_mono hf false
  have z : transfer F false C = 0 := by
    rw [transfer,hz]
    ext i j
    simp [outerBlock,basisState]
  obtain ⟨c,hc⟩ := hc
  apply le_antisymm
  · simpa only [transfer_hom,z,smul_zero] using ht hc
  · simpa [transfer,outerBlock] using ht ha.nonneg

theorem exterior_value {F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I)}
    (hf : Monotone F) {A C : HermSpace I} (ha : A.PosSemidef)
    (hc : ∃ c : ℝ, A ≤ c • C)
    (hz : F (basisState false ⊗ₖ C) = basisState false ⊗ₖ C)
    {q z : ℝ} (hq : 0 < q) {Z : HermSpace Bool} (hZ : Z true true = z)
    (h : F (coinState q ⊗ₖ A) = Z ⊗ₖ A) :
    transfer F true A = (z / q) • A := by
  have t : outerBlock (Z ⊗ₖ A) = z • A := by
    ext i j
    simp [outerBlock,hZ,Complex.real_smul]
  have eq := congrArg outerBlock h
  rw [t,coinState,add_kronecker,smul_kronecker,smul_kronecker,map_add,map_smul,map_smul] at eq
  change (1-q) • transfer F false A + q • transfer F true A = z • A at eq
  rw [transfer_zero hf ha hc hz,smul_zero,zero_add] at eq
  rw [div_eq_inv_mul,← smul_smul,← eq,inv_smul_smul₀ hq.ne']

variable [Fintype I]

theorem dominated_value {F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I)}
    (hf : Monotone F) {A B : HermSpace I} (ha : A.trace = 1) (hb : B.trace = 1)
    (hc : ∃ c : ℝ, A ≤ c • B)
    {a b : ℝ} (bb : 0 ≤ b)
    (fa : transfer F true A = a • A) (fb : transfer F true B = b • B) : a ≤ b := by
  obtain ⟨c,hc⟩ := hc
  have cmp (n : ℕ) : a ^ n • A ≤ (c * b ^ n) • B := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      simpa only [transfer_hom,fa,fb,smul_smul,pow_succ,mul_assoc] using transfer_mono hf true ih
  have tr (n : ℕ) : a ^ n ≤ c * b ^ n := by
    have u := (Matrix.le_iff.mp (cmp n)).trace_nonneg
    rw [trace_sub,trace_smul,trace_smul,ha,hb,Complex.real_smul,Complex.real_smul,
        mul_one,mul_one,← Complex.ofReal_sub,Complex.zero_le_real,sub_nonneg] at u
    exact u
  rcases bb.eq_or_lt with z|p
  · simpa [← z] using tr 1
  by_contra! lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div p).mpr lt)
  rw [div_pow,lt_div_iff₀ (pow_pos p n)] at hn
  exact hn.not_ge (tr n)

variable [DecidableEq I] [Nonempty I]

theorem faithful_bound {A B : HermSpace I} (ha : A.PosDef) (hb : B.PosDef) :
    ∃ c : ℝ, A ≤ c • B := by
  obtain ⟨r,hr,hle⟩ := (CFC.exists_pos_algebraMap_le_iff B hb.isHermitian.isSelfAdjoint).2
    (fun x hx => hb.isStrictlyPositive.spectrum_pos hx)
  have hu := IsSelfAdjoint.le_algebraMap_norm_self A ha.isHermitian.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at hu hle
  refine ⟨‖A‖ / r,hu.trans ?_⟩
  have e := smul_le_smul_of_nonneg_left hle (div_nonneg (norm_nonneg A) hr.le)
  rwa [smul_smul,div_mul_cancel₀ _ hr.ne'] at e

theorem anchor_separation {F : HermSpace (Bool × I) →ₗ[ℝ] HermSpace (Bool × I)}
    (hf : Monotone F) {A B C : HermSpace I} (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef)
    (ta : A.trace = 1) (tb : B.trace = 1)
    (hz : F (basisState false ⊗ₖ C) = basisState false ⊗ₖ C)
    {U V : HermSpace Bool} {u v : ℝ} (hu : U true true = u) (hv : V true true = v)
    (pu : 0 ≤ u) (pv : 0 ≤ v)
    (e₁ : F (coinState (1/3) ⊗ₖ A) = U ⊗ₖ A)
    (e₂ : F (coinState (2/3) ⊗ₖ B) = V ⊗ₖ B) :
    2*u = v ∧ (1/60 ≤ |u - 1/10| ∨ 1/60 ≤ |v - 3/20|) := by
  have f := exterior_value hf ha.posSemidef (faithful_bound ha hc) hz (by norm_num) hu e₁
  have g := exterior_value hf hb.posSemidef (faithful_bound hb hc) hz (by norm_num) hv e₂
  have eq := le_antisymm
    (dominated_value hf ta tb (faithful_bound ha hb) (div_nonneg pv (by norm_num)) f g)
    (dominated_value hf tb ta (faithful_bound hb ha) (div_nonneg pu (by norm_num)) g f)
  have t : 2*u = v := by linarith
  refine ⟨t,?_⟩
  by_contra! hh
  obtain ⟨l,_⟩ := abs_lt.mp hh.1
  obtain ⟨_,r⟩ := abs_lt.mp hh.2
  linarith

end StateMixtures
