import Resolution

noncomputable section
namespace LieMemory
open Submodule Matrix Module BlockDiagMemory
open scoped InnerProductSpace MatrixOrder ComplexOrder
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {h d m n e t : ℕ}
  {X : Fin h → Space d}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem annihilates {n : ℕ} (W : Fin n → Submodule ℂ E)
    (h : ∀ x, ∑ k, (W k).starProjection x = x) {i j : Fin n} (ne : i ≠ j)
    (x : E) : (W i).starProjection ((W j).starProjection x) = 0 := by
  let y := (W j).starProjection x
  have z : ∑ k ∈ Finset.univ.erase j, (W k).starProjection y = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),h,
      starProjection_eq_self_iff.mpr (show y ∈ W j from proj_in _ _),sub_self]
  have t : ∑ k ∈ Finset.univ.erase j, (⟪(W k).starProjection y,y⟫_ℂ).re = 0 := by
    rw [← Complex.re_sum,← sum_inner,z,inner_zero_left,Complex.zero_re]
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => re_inner_starProjection_nonneg (W k) y)).mp t i
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
  rw [re_inner_starProjection_eq_normSq] at eq
  have zero : (W i).orthogonalProjectionOnto y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp eq)
  change (W i).starProjection y = 0
  rw [starProjection_apply,zero]
  rfl

end

def acts (A : I → Matrix ι ι ℂ) (i : I) := toEuclideanLin (A i)

theorem matrix_adjoint_closed {A : I → Matrix ι ι ℂ}
    (adj : ∀ i, ∃ j, (A i)ᴴ = A j) : AdjointClosed (acts A) := by
  intro i
  obtain ⟨j,hj⟩ := adj i
  refine ⟨j, fun x y => ?_⟩
  rw [acts,acts,← hj,toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_inner_left _ _ _).symm

theorem matrix_split {A : I → Matrix ι ι ℂ} (adj : AdjointClosed (acts A)) :
    ∃ (n : ℕ) (W : Fin n → Submodule ℂ (VectorSpace ι)),
      (∀ i, SimplePiece (acts A) (W i)) ∧
      ∑ i, matrixProjection (W i) = 1 ∧
      (∀ i j, Commute (matrixProjection (W i)) (A j)) ∧
      ∀ i j, i ≠ j → matrixProjection (W i) * matrixProjection (W j) = 0 := by
  obtain ⟨u,W,b,c⟩ := splitting (P := ⊤) adj (fun _ _ _ => mem_top)
  have eq (x) : ∑ i, (W i).starProjection x = x := by
    rw [c,starProjection_top]
    rfl
  refine ⟨u,W,fun i => (b i).2,projection_complete W eq,?_,?_⟩
  · intro i j
    exact projection_comm _ _ (commutes_projector adj (b i).2.2.1 j)

  · intro i j ne
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [matrix_act_mul,acts_projection,acts_projection,map_zero]
    exact annihilates W eq ne x

theorem resolve_from_dimension {A : I → Matrix (Word d m) (Word d m) ℂ}
    (adj : AdjointClosed (acts A))
    (belongs : ∀ M : Matrix (Word d m) (Word d m) ℂ, (∀ j, Commute M (A j)) →
      ∀ i, Commute M (copies X m i))
    (bound : ∀ P, SimplePiece (acts A) P → finrank ℂ P ≤ t^e * (m+1)^e) :
    Nonempty (OrderedBlocks X m e t) := by
  obtain ⟨u,W,hW,res,hcomm,_⟩ := matrix_split adj
  refine ⟨⟨u,fun i => matrixProjection (W i),res,fun _ => projection_adjoint _,
    fun _ => projection_idem _, fun i j => belongs _ (hcomm j) i,fun j => ?_⟩⟩
  apply projection_factor_bound
  simpa [Fintype.card_fun,mul_pow] using bound _ (hW j)

theorem upper_from_dimension (aux : Bool) (hf : ∀ i, IsFaithfulState (X i))
    (le : m ≤ n) (ht : 0 < t) {A : I → Matrix (Word d m) (Word d m) ℂ}
    (adj : AdjointClosed (acts A))
    (belongs : ∀ M : Matrix (Word d m) (Word d m) ℂ, (∀ j, Commute M (A j)) →
      ∀ i, Commute M (copies X m i))
    (bound : ∀ P, SimplePiece (acts A) P → finrank ℂ P ≤ t^e * (m+1)^e) :
    cost aux X n m ≤ t^e * (m+1)^e :=
  ordered_upper aux hf le ht (resolve_from_dimension adj belongs bound).some

theorem rows_upper (aux : Bool) (hf : ∀ i, IsFaithfulState (X i))
    (le : m ≤ n) (ht : 0 < t)
    (bound : ∀ P, SimplePiece (acts (copies X m)) P → finrank ℂ P ≤ t^e * (m+1)^e) :
    cost aux X n m ≤ t^e * (m+1)^e := by
  apply upper_from_dimension aux hf le ht _ (fun _ h => h) bound
  exact matrix_adjoint_closed fun i =>
    ⟨i,tensorPowerMat_isHermitian (hf i).1.isHermitian _⟩

end LieMemory
