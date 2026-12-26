import QuantumCommon.OrbitProduct

/-! A product corner with one-dimensional first range produces
a product vector in the image of one branch of the resolution. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker
variable {r d a : ℕ} {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
    {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ} {u : Fin d → ℂ}

private theorem tap_column (hcol : ∀ x, ∃ c : ℂ, P *ᵥ x = c • u)
    (y : Fin d × Fin a → ℂ) :
    ∃ w : Fin a → ℂ, (P ⊗ₖ Q) *ᵥ y = fun z => u z.1 * w z.2 := by
  let f := fun b i => ∑ j, Q b j * y (i,j)
  choose w hw using fun b => hcol (f b)
  refine ⟨w,?_⟩
  funext z
  have he : ((P ⊗ₖ Q) *ᵥ y) z = (P *ᵥ f z.2) z.1 := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
      f,Finset.mul_sum,mul_assoc]
  rw [he,hw,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem tap_hit (hep : E * P = P) (hq : Q ≠ 0) (hu : u ≠ 0)
    (hp : P *ᵥ u = u) (hcol : ∀ x, ∃ c : ℂ, P *ᵥ x = c • u)
    (hs : (∑ j, L j) = E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))
    (hc : ∀ j, L j * (P ⊗ₖ Q) = (P ⊗ₖ Q) * L j) :
    ∃ j, ∃ v w : Fin a → ℂ, w ≠ 0 ∧
      L j *ᵥ (fun z => u z.1 * v z.2) = (fun z => u z.1 * w z.2) := by
  obtain ⟨x,hx⟩ : ∃ x, Q *ᵥ x ≠ 0 := by
    by_contra! h
    exact hq (Matrix.ext_of_mulVec_single (fun j => by rw [h,zero_mulVec]))
  let v := Q *ᵥ x
  let y : Fin d × Fin a → ℂ := fun z => u z.1 * v z.2
  have hy : y ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    exact fun h => mul_ne_zero hi hj (congrFun h (i,j))
  have heu : E *ᵥ u = u := by
    calc
      _ = E *ᵥ (P *ᵥ u) := by rw [hp]
      _ = _ := by rw [mulVec_mulVec,hep,hp]
  obtain ⟨j,hj⟩ : ∃ j, L j *ᵥ y ≠ 0 := by
    by_contra! hz
    have h : (∑ j, L j) *ᵥ y = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero (fun j _ => hz j)
    rw [hs,show y = (fun z => u z.1 * v z.2) from rfl,orbit_product_vector,heu,one_mulVec] at h
    exact hy h
  let z : Fin d × Fin a → ℂ := fun i => u i.1 * x i.2
  have he : (P ⊗ₖ Q) *ᵥ z = y := by
    unfold z
    rw [orbit_product_vector,hp]
  obtain ⟨w,hw⟩ := tap_column (Q := Q) hcol (L j *ᵥ z)
  have h : L j *ᵥ y = (fun i => u i.1 * w i.2) := by
    rw [← he,mulVec_mulVec,hc,← mulVec_mulVec,hw]
  refine ⟨j,v,w,?_,h⟩
  intro hz
  apply hj
  rw [h,hz]
  funext i
  exact mul_zero _

end QuantumCommon
