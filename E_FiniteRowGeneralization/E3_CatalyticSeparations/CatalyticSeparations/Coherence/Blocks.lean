import Coherence.Domain

namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

def L {G T : Type} [Fintype G] [Fintype T] (W : T → Sq G) (A : Sq G) : Sq G :=
  ∑ t, (W t)ᴴ * A * W t

variable {I J K G : Type}

def slice (A : Matrix (I × G) (J × G) ℂ) (i : I) (j : J) : Sq G :=
  A.submatrix (Prod.mk i) (Prod.mk j)

theorem sliceMul [Fintype J] [Fintype G] (A : Matrix (I × G) (J × G) ℂ)
    (B : Matrix (J × G) (K × G) ℂ) (i : I) (k : K) :
    slice (A * B) i k = ∑ j, slice A i j * slice B j k := by
  ext p q
  simp only [slice, submatrix_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem sliceStar (A : Matrix (I × G) (J × G) ℂ) (i : I) (j : J) :
    slice Aᴴ j i = (slice A i j)ᴴ := by
  ext p q
  rfl

theorem sliceTensor (D : Sq I) (H : Sq G) (i j : I) :
    slice (D ⊗ₖ H) i j = D i j • H := by
  ext p q
  rfl

theorem sliceLeft [Fintype I] [DecidableEq I] [Fintype G] (H : Sq G)
    (A : Matrix (I × G) (J × G) ℂ) (i : I) (j : J) :
    slice (((1 : Sq I) ⊗ₖ H) * A) i j = H * slice A i j := by
  rw [sliceMul]
  simp [sliceTensor, Matrix.one_apply, ite_smul, ite_mul]

theorem sliceRight [Fintype J] [DecidableEq J] [Fintype G] (H : Sq G)
    (A : Matrix (I × G) (J × G) ℂ) (i : I) (j : J) :
    slice (A * ((1 : Sq J) ⊗ₖ H)) i j = slice A i j * H := by
  rw [sliceMul]
  simp [sliceTensor, Matrix.one_apply, ite_smul, mul_ite]

theorem sliceSum {T : Type} [Fintype T] (A : T → Matrix (I × G) (J × G) ℂ)
    (i : I) (j : J) : slice (∑ t, A t) i j = ∑ t, slice (A t) i j := by
  ext p q
  simp only [slice, submatrix_apply, Matrix.sum_apply]

theorem sliceExt {A B : Matrix (I × G) (J × G) ℂ}
    (h : ∀ i j, slice A i j = slice B i j) : A = B := by
  ext ⟨i,p⟩ ⟨j,q⟩
  exact congrArg (fun M : Sq G => M p q) (h i j)

/-- Trace the system index in the compressed equations. Commutation for every
ancillary block lifts to commutation on the full rectangular Kraus matrices. -/
theorem slicing {G I J T : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype T] (W : T → Matrix (I × G) (J × G) ℂ) :
    ∃ R : T × I × J → Sq G,
      (∀ (H : Sq G) (D : Sq J), (∑ t, (W t)ᴴ * ((1 : Sq I) ⊗ₖ H) * W t) = D ⊗ₖ H →
        L R H = D.trace • H) ∧
      ∀ (H ρ : Sq G), (∀ t, H * R t * ρ = R t * H * ρ) →
        ∀ t, ((1 : Sq I) ⊗ₖ H) * W t * ((1 : Sq J) ⊗ₖ ρ) =
          W t * ((1 : Sq J) ⊗ₖ H) * ((1 : Sq J) ⊗ₖ ρ) := by
  refine ⟨fun t => slice (W t.1) t.2.1 t.2.2, ?_, ?_⟩
  · intro H D h
    have row (j : J) :
        (∑ t, ∑ i, (slice (W t) i j)ᴴ * H * slice (W t) i j) = D j j • H := by
      rw [← sliceTensor, ← h, sliceSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sliceMul]
      simp only [sliceRight, sliceStar]
    simp only [L,Fintype.sum_prod_type,Matrix.trace,diag_apply,Finset.sum_smul,← row]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  · intro H ρ h t
    refine sliceExt fun i j => ?_
    rw [sliceRight, sliceRight, sliceLeft, sliceRight]
    exact h (t,i,j)

end CatSepAnchor
