import PinDiffRestore
import ScaleChoice

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

open CongruentForms

variable {U : Type} [Fintype U] [DecidableEq U]

def diffGroup (f : I → U) (j : U) : Sq I :=
  diagonal (fun i => if f i = j then 1 else 0)

theorem diffGroup_family (f : I → U) : ProjectionFamily (diffGroup f) := by
  constructor
  · intro j
    ext i k : 1
    by_cases h : i = k
    · subst k
      simp [diffGroup]
    · simp [diffGroup,diagonal_apply,h,Ne.symm h]
  · intro j
    ext i k : 1
    by_cases h : i = k
    · subst k
      by_cases u : f i = j <;> simp [diffGroup,u]
    · simp [diffGroup,diagonal_apply,h]
  · intro i j ne
    ext x y : 1
    by_cases h : x = y
    · subst y
      by_cases u : f x = i
      · simp [diffGroup,u,ne]
      · simp [diffGroup,u]
    · simp [diffGroup,diagonal_apply,h]
  · ext i j : 1
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply,diffGroup,Matrix.one_apply]
    · simp [Matrix.sum_apply,diffGroup,diagonal_apply,h,Matrix.one_apply]

theorem diffGroup_eval (f : I → U) (m : U → ℝ) :
    binEval (diffGroup f) m = diagonal (fun i => (m (f i) : ℂ)) := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [binEval,diffGroup,Matrix.sum_apply]
  · simp [binEval,diffGroup,Matrix.sum_apply,diagonal_apply,h]

theorem diffGroup_annihilate (f : I → U) {a b : U}
    (h : ∀ x y, f x = a → f y = b → T x y = 0) :
    diffGroup f a * T * diffGroup f b = 0 := by
  ext x y : 1
  by_cases i : f x = a
  · by_cases j : f y = b
    · simp [diffGroup,i,j,h x y i j]
    · simp [diffGroup,j]
  · simp [diffGroup,i]

theorem diff_grouped {V : Sq I} (l : Vᴴ * V = 1) (h : V * Vᴴ = 1)
    (f : I → U) (m : U → ℝ) (eq : H = V * diagonal (fun i => (m (f i) : ℂ)) * Vᴴ)
    (K : E → Sq I) (size : (Fintype.card U : ℝ) ≤ exp t) (pm : ∀ a, 0 < m a)
    (cut : ∀ x y j, exp t * m (f y) < m (f x) → (Vᴴ * K j * V) x y = 0) :
    DiffSlice H K t := by
  let P := diffGroup f
  have p : ProjectionFamily P := diffGroup_family f
  refine ⟨U,inferInstance,fun i => V * P i * Vᴴ,m,⟨?_,?_,?_,?_⟩,size,?_,pm,?_⟩
  · intro i
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,p.herm,Matrix.mul_assoc]
  · intro i
    rw [atAngle_rotate V l,p.idem]
  · intro i j n
    rw [atAngle_rotate V l,p.orth i j n,Matrix.mul_zero,Matrix.zero_mul]
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,p.total,Matrix.mul_one,h]
  · rw [eq,← diffGroup_eval,binEval,binEval,Matrix.mul_sum,Matrix.sum_mul]
    simp only [P,Matrix.mul_smul,Matrix.smul_mul]
  · intro a b j g
    have q : P a * (Vᴴ * K j * V) * P b = 0 := by
      apply diffGroup_annihilate
      intro x y i k
      exact cut x y j (by rwa [i,k])
    have r := congrArg (fun M : Sq I => V * M * Vᴴ) q
    simpa only [Matrix.mul_assoc,Matrix.mul_zero,Matrix.zero_mul] using r

def diffType (a : Fin n → I) : ↥(typeSet I n) :=
  ⟨wordType a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

theorem diff_word_diag (m : I → ℝ) (n : ℕ) :
    tensorPowerMat (diagonal (fun i => (m i:ℂ))) n =
      diagonal (fun a => ((∏ i, m i ^ (diffType a).val i : ℝ) : ℂ)) := by
  ext a b : 1
  rw [tensorPowerMat_apply]
  by_cases e : a = b
  · subst b
    simp only [diagonal_apply_eq,diffType,← word_prod,Complex.ofReal_prod]
  · obtain ⟨i,h⟩ := Function.ne_iff.mp e
    rw [diagonal_apply_ne _ e]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ h)

theorem diff_type_count (I : Type) [Fintype I] [DecidableEq I] (h : 0 < t) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card ↥(typeSet I n) : ℝ) ≤ exp (t*n) := by
  filter_upwards [log_small h (Fintype.card I : ℝ)] with n p
  rw [Fintype.card_coe]
  refine le_trans (Nat.cast_le.mpr (type_card I n)) ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,← Real.log_le_log_iff (by positivity) (exp_pos _),
    Real.log_pow,Real.log_exp]
  linarith [mul_nonneg h.le (Nat.cast_nonneg (α:=ℝ) n)]

end PinnedRates
#print axioms PinnedRates.diffGroup
#print axioms PinnedRates.diffGroup_family
#print axioms PinnedRates.diffGroup_eval
#print axioms PinnedRates.diffGroup_annihilate
#print axioms PinnedRates.diff_grouped
#print axioms PinnedRates.diffType
#print axioms PinnedRates.diff_word_diag
#print axioms PinnedRates.diff_type_count