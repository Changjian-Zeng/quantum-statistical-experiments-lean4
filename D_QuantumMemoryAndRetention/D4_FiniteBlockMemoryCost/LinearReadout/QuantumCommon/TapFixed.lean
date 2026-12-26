import QuantumCommon.TapHit

/-! A hit in a product corner leaves the second coordinate
in the fixed space of the auxiliary projection. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker
variable {r d a : ℕ} {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
    {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ} {u : Fin d → ℂ}

private theorem tap_factor (hcol : ∀ x, ∃ c : ℂ, P *ᵥ x = c • u)
    (y : Fin d × Fin a → ℂ) :
    ∃ w : Fin a → ℂ, (P ⊗ₖ Q) *ᵥ y = fun z => u z.1 * (Q *ᵥ w) z.2 := by
  choose w hw using fun j => hcol (fun i => y (i,j))
  refine ⟨w,?_⟩
  funext z
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (hw j) z.1
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at h
  calc
    _ = Q z.2 j * ∑ i, P z.1 i * y (i,j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h]; ring

theorem tap_hit_fixed (hep : E * P = P) (hq : Q ≠ 0) (hq2 : Q * Q = Q)
    (hu : u ≠ 0) (hp : P *ᵥ u = u) (hcol : ∀ x, ∃ c : ℂ, P *ᵥ x = c • u)
    (hs : (∑ j, L j) = E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))
    (hc : ∀ j, L j * (P ⊗ₖ Q) = (P ⊗ₖ Q) * L j) :
    ∃ j, ∃ v w : Fin a → ℂ, w ≠ 0 ∧ Q *ᵥ w = w ∧
      L j *ᵥ (fun z => u z.1 * v z.2) = (fun z => u z.1 * w z.2) := by
  obtain ⟨x,hx⟩ : ∃ x, Q *ᵥ x ≠ 0 := by
    by_contra! h
    exact hq (Matrix.ext_of_mulVec_single (fun j => by rw [h,zero_mulVec]))
  let y : Fin d × Fin a → ℂ := fun z => u z.1 * x z.2
  let T := P ⊗ₖ Q
  have ht : T *ᵥ y = fun z => u z.1 * (Q *ᵥ x) z.2 := by
    unfold T y
    rw [orbit_product_vector,hp]
  obtain ⟨j,hj⟩ : ∃ j, L j *ᵥ (T *ᵥ y) ≠ 0 := by
    by_contra! hz
    have h : (∑ j, L j) *ᵥ (T *ᵥ y) = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero (fun j _ => hz j)
    rw [hs,mulVec_mulVec,show T = P ⊗ₖ Q from rfl,← mul_kronecker_mul,hep,one_mul] at h
    rw [ht] at h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hx
    exact mul_ne_zero hi hb (congrFun h (i,b))
  obtain ⟨w,hw⟩ := tap_factor (Q := Q) hcol (L j *ᵥ y)
  have h : L j *ᵥ (T *ᵥ y) = (fun i => u i.1 * (Q *ᵥ w) i.2) := by
    unfold T
    rw [mulVec_mulVec,hc,← mulVec_mulVec,hw]
  refine ⟨j,Q *ᵥ x,Q *ᵥ w,?_,by rw [mulVec_mulVec,hq2],by rwa [ht] at h⟩
  intro hz
  apply hj
  rw [h,hz]
  funext i
  exact mul_zero _

end QuantumCommon
