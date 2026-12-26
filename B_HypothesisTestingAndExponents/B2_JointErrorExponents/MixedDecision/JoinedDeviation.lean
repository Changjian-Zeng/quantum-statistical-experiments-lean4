import MergedHarmonic
import FoldedIntersection
noncomputable section
namespace MultipleDecisions
open Matrix Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {H A B I J : Type} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype I] [Fintype J] [LinearOrder I] [DecidableEq J]
  {V : Matrix H A ℂ} {U : Matrix H B ℂ} {g : A → I} {e : B → J}

omit [Fintype I] [Fintype J] [LinearOrder I] [DecidableEq J] [DecidableEq H]
  [Fintype A] [Fintype B] in
theorem combined_grouped (hv : grouped (Vᴴ * V) g) (hu : grouped (Uᴴ * U) e) :
    grouped (joinedGram V U) (Sum.map g e) := by
  rintro (x|x) (y|y) h <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq] at h
  · simpa [joinedGram,joinedColumns,Matrix.mul_apply] using hv x y h
  · contradiction
  · contradiction
  · simpa [joinedGram,joinedColumns,Matrix.mul_apply] using hu x y h

omit [Fintype I] [Fintype J] [DecidableEq H] [Fintype H] in
theorem combined_projection [LinearOrder (I ⊕ J)] (V : Matrix H A ℂ) (U : Matrix H B ℂ)
    (g : A → I) (e : B → J) (a : I ⊕ J) :
    groupProjection (joinedColumns V U) (Sum.map g e) a =
      Sum.elim (groupProjection V g) (fun j => U * mask e j * Uᴴ) a := by
  cases a <;> ext x y <;>
    simp [groupProjection,mask,Matrix.mul_apply,Matrix.diagonal_apply,joinedColumns,Fintype.sum_sum_type]

omit [DecidableEq H] in
theorem joined_fourth (hv : grouped (Vᴴ * V) g) (hu : grouped (Uᴴ * U) e)
    {z : ℝ} (hz : 0 ≤ z)
    (vv : ∀ i j, i ≠ j → (groupProjection V g i * groupProjection V g j).trace.re ^ 2 ≤ z)
    (vu : ∀ i j, (groupProjection V g i * (U * mask e j * Uᴴ)).trace.re ^ 2 ≤ z)
    (uu : ∀ i j, i ≠ j → ((U * mask e i * Uᴴ) * (U * mask e j * Uᴴ)).trace.re ^ 2 ≤ z) :
    joinedDeviation V U ^ 4 ≤ ((Fintype.card I:ℝ)+Fintype.card J)^4 * z := by
  let o : LinearOrder (I ⊕ J) := LinearOrder.lift' (Fintype.equivFin (I ⊕ J)) (Fintype.equivFin _).injective
  let P := groupProjection (joinedColumns V U) (Sum.map g e)
  let f := fun ij : (I ⊕ J) × (I ⊕ J) =>
    if ij.1 = ij.2 then (0:ℝ) else (P ij.1 * P ij.2).trace.re
  have h (ij : (I ⊕ J) × (I ⊕ J)) : f ij ^ 2 ≤ z := by
    unfold f
    split
    · simpa using hz
    next ne =>
      unfold P
      rw [combined_projection,combined_projection]
      rcases ij with ⟨i|i,j|j⟩
      · exact vv i j (fun a => ne (congrArg Sum.inl a))
      · exact vu i j
      · rw [trace_mul_comm]; exact vu j i
      · exact uu i j (fun a => ne (congrArg Sum.inr a))
  have b := sum_fourth f h
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_sum,Nat.cast_mul,Nat.cast_add,
    ← sq,← pow_mul] at b
  unfold joinedDeviation joinedGram
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul (deviation _),deviation_trace (combined_grouped hv hu)]
  refine le_trans (le_of_eq ?_) b
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases eq : i = j <;> simp [f,P,eq]

end MultipleDecisions
