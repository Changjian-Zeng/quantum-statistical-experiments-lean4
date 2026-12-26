import FlagCriteria

noncomputable section
namespace FlagSlopes
open Matrix QuantumFlags
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1250000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]

def read (K : R → Matrix (J × O) (I × J) ℂ) (j k : J) (r : R) : Matrix O I ℂ :=
  (K r).submatrix (fun x => (k,x)) (fun x => (x,j))

omit [Fintype I] in
theorem read_tp (K : R → Matrix (J × O) (I × J) ℂ) (tp : ∑ r, (K r)ᴴ * K r = 1)
    (j : J) : ∑ k, ∑ r, (read K j k r)ᴴ * read K j k r = 1 := by
  ext x y
  have h := congrArg (fun A => A (x,j) (y,j)) tp
  rw [Finset.sum_comm]
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,read,
    Matrix.submatrix_apply,Fintype.sum_prod_type,Matrix.one_apply,Prod.mk.injEq,
    and_true] using h

omit [DecidableEq I] [Fintype O] in
theorem read_action (K : R → Matrix (J × O) (I × J) ℂ) (a : J → ℝ)
    (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (h : ∑ r, K r * (X ⊗ₖ labelState a) * (K r)ᴴ = labelState a ⊗ₖ U) (k : J) :
    ∑ j, a j • (∑ r, read K j k r * X * (read K j k r)ᴴ) = a k • U := by
  ext x y
  have m := congrArg (fun A => A (k,x) (k,y)) h
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,labelState,Matrix.diagonal_apply,
    ite_true,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ] at m
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,
    Matrix.mul_apply,Matrix.conjTranspose_apply,read,Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ m
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

structure Labels (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  R : Type
  [branches : Fintype R]
  a : J → ℝ
  b : J → ℝ
  K : J → J → R → Matrix O I ℂ
  ha : ∀ j, 0 < a j
  hb : ∀ j, 0 < b j
  ma : ∑ j, a j = 1
  mb : ∑ j, b j = 1
  tp : ∀ j, ∑ k, ∑ r, (K j k r)ᴴ * K j k r = 1
  left : ∀ k, ∑ j, a j • (∑ r, K j k r * X * (K j k r)ᴴ) = a k • U
  right : ∀ k, ∑ j, b j • (∑ r, K j k r * Y * (K j k r)ᴴ) = b k • V

attribute [instance] Labels.finite Labels.dec Labels.branches

variable {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem labels_iff : Nonempty (Labels X Y U V) ↔ HasClassicalReturn X Y U V := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.J,t.finite,t.dec,t.a,t.b,t.ha,t.hb,t.ma,t.mb,t.J × t.J × t.R,inferInstance,
      taggedKraus t.K,tagged_tp t.K t.tp,tagged_action t.K X t.a U t.left,
      tagged_action t.K Y t.b V t.right⟩
  rintro ⟨J, fj, dj, a, b, ha, hb, ma, mb, R, fr, K, tp, left, right⟩
  exact ⟨⟨J,R,a,b,read K,ha,hb,ma,mb,read_tp K tp,read_action K a X U left,
    read_action K b Y V right⟩⟩

end FlagSlopes

