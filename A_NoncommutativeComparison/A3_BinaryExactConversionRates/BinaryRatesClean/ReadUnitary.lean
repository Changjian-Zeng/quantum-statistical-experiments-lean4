import ReadMatrix
import ReadInverse

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits SphereMoments SphereCalculus MeasureTheory
open CongruentForms QuantumCommon ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {D E L : Type}

def polyMove [Fintype D] (U : Matrix E D ℂ) (P : D → Polynomial ℂ) :
    E → Polynomial ℂ :=
  fun i => ∑ j, Polynomial.C (U i j) * P j

theorem vec_move [Fintype D] (U : Matrix E D ℂ) (P : D → Polynomial ℂ) (z : ℂ) :
    vecAt (polyMove U P) z = U *ᵥ vecAt P z := by
  funext i
  simp only [polyMove, vecAt, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, mulVec, dotProduct]

theorem energy_move (k : PhaseLabel L) (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (l : Uᴴ * U = 1) (e : ∀ i, U * X.val i = Y.val i * U)
    (P : X.D → Polynomial ℂ) :
    labelEnergy Y 0 k.pick (polyMove U P) = labelEnergy X 0 k.pick P := by
  apply integral_congr_ae
  filter_upwards with w
  simp only [labelForm, vec_move, inverseForm]
  rw [mulVec_mulVec, ← jdGram_pull,
    ← form_inv_unitary (X.hp (k.pick w)) (Y.hp (k.pick w)) (e (k.pick w)),
    ← Matrix.mul_assoc, l, Matrix.one_mul]

variable [Fintype L]

theorem low_move (k : PhaseLabel L) (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (l : Uᴴ * U = 1) (e : ∀ i, U * X.val i = Y.val i * U)
    (x : X.D → ℂ) : low k Y (U *ᵥ x) ≤ low k X x := by
  apply (low_glb k X x).2
  rintro _ ⟨P,rfl,rfl⟩
  rw [← vec_move, ← energy_move k X Y U l e]
  exact low_le k Y _

theorem low_unitary (k : PhaseLabel L) (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (l : Uᴴ * U = 1) (r : U * Uᴴ = 1) (e : ∀ i, U * X.val i = Y.val i * U)
    (x : X.D → ℂ) : low k Y (U *ᵥ x) = low k X x := by
  have a (i) : Uᴴ * Y.val i = X.val i * Uᴴ := by
    have q := congrArg Matrix.conjTranspose (e i).symm
    rwa [conjTranspose_mul, conjTranspose_mul, (Y.hp i).1.eq, (X.hp i).1.eq] at q
  have b := low_move k Y X Uᴴ (by rw [conjTranspose_conjTranspose, r]) a (U *ᵥ x)
  rw [mulVec_mulVec, l, one_mulVec] at b
  exact le_antisymm (low_move k X Y U l e x) b

theorem read_unitary (k : PhaseLabel L) (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (l : Uᴴ * U = 1) (r : U * Uᴴ = 1) (e : ∀ i, U * X.val i = Y.val i * U) :
    U * readOp k X = readOp k Y * U := by
  have a := read_pos k X
  have b := read_pos k Y
  have inj : Function.Injective U.mulVec := by
    have inv : Function.LeftInverse Uᴴ.mulVec U.mulVec :=
      fun x => by rw [mulVec_mulVec, l, one_mulVec]
    exact inv.injective
  have q : Uᴴ * (readOp k Y)⁻¹ * U = (readOp k X)⁻¹ := by
    apply quad_unique (b.inv.conjTranspose_mul_mul_same inj) a.inv
    intro x
    have s := low_unitary k X Y U l r e x
    rw [← read_value, ← read_value, inverseForm, inverseForm, mulVec_mulVec,
      ← jdGram_pull, ← Matrix.mul_assoc] at s
    exact s
  have t : U * (readOp k X)⁻¹ = (readOp k Y)⁻¹ * U := by
    rw [← q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, r, Matrix.one_mul]
  let _ := a.isUnit.invertible
  let _ := b.isUnit.invertible
  simpa only [Matrix.inv_inv_of_invertible] using form_inv_unitary a.inv b.inv t

end CircleRead

#print axioms CircleRead.polyMove
#print axioms CircleRead.vec_move
#print axioms CircleRead.energy_move
#print axioms CircleRead.low_move
#print axioms CircleRead.low_unitary
#print axioms CircleRead.read_unitary
