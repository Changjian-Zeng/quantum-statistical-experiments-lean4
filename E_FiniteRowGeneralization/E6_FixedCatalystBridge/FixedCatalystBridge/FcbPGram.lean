import FcbBase

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {T I D E : Type} 

theorem ray_state [Fintype I] {x : I → ℂ} (hx : star x ⬝ᵥ x = 1) :
    IsQuantumState (vecProj x) := by
  refine ⟨vecProj_posSemidef _,?_⟩
  rw [vecProj,trace_vecMulVec,dotProduct_comm,hx]

theorem ray_tensor [Fintype I] (x : T → I → ℂ) (n : ℕ) :
    ∃ z : T → (Fin n → I) → ℂ, (∀ i, tensorPowerMat (vecProj (x i)) n = vecProj (z i)) ∧
      ∀ i j, star (z i) ⬝ᵥ z j = (star (x i) ⬝ᵥ x j)^n := by
  let z := fun (i : T) (w : Fin n → I) => ∏ t, x i (w t)
  refine ⟨z,?_,?_⟩
  · intro i
    ext a b : 1
    simp only [tensorPowerMat_apply,vecProj_apply,Finset.prod_mul_distrib,z,
      Complex.star_def,map_prod]
  intro i j
  simp only [dotProduct,Pi.star_apply,z,Complex.star_def,map_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun k => starRingEnd ℂ (x i k) * x j k)]
  simp

theorem ray_letter [Fintype T] [DecidableEq T] (A : Matrix I T ℂ) (i : T) :
    A * single i i (1:ℂ) * Aᴴ = vecProj (fun a => A a i) := by
  ext a b : 1
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,vecProj_apply]

variable [Fintype T] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] {x : T → I → ℂ} {Y : T → Sq D}

theorem ray_column_iff :
    Exact (fun i => vecProj (x i)) Y ↔
      ∃ r : ℕ, ∃ z : T → Fin r → D → ℂ,
        (∀ i j, ∑ e, star (z i e) ⬝ᵥ z j e = star (x i) ⬝ᵥ x j) ∧
        ∀ i, ∑ e, vecProj (z i e) = Y i := by
  classical
  let A : Matrix I T ℂ := .of fun a i => x i a
  have eq : (fun i => vecProj (x i)) = fun i => A * single i i (1:ℂ) * Aᴴ :=
    funext fun i => (ray_letter A i).symm
  rw [eq,unrestricted_iff,gram_family_iff _ Fintype.card_pos]
  constructor
  · rintro ⟨r,B,_,hg,hy⟩
    refine ⟨r,fun i e a => B e a i,?_,fun i => ?_⟩
    · intro i j
      have h := congrArg (fun C : Sq T => C i j) hg
      rw [Matrix.sum_apply] at h
      exact h
    simpa only [ray_letter] using hy i
  rintro ⟨r,z,hg,hy⟩
  let B : Fin r → Matrix D T ℂ := fun e => .of fun a i => z i e a
  refine ⟨r,B,fun _ => rank_le_card_height _,?_,fun i => ?_⟩
  · ext i j : 1
    rw [Matrix.sum_apply]
    exact hg i j
  simp only [ray_letter,B,of_apply,hy]

theorem ray_columns [Fintype E] (z : T → E → D → ℂ)
    (hg : ∀ i j, ∑ e, star (z i e) ⬝ᵥ z j e = star (x i) ⬝ᵥ x j)
    (hy : ∀ i, ∑ e, vecProj (z i e) = Y i) :
    Exact (fun i => vecProj (x i)) Y := by
  let a := (Fintype.equivFin E).symm
  refine ray_column_iff.mpr ⟨_,fun i e => z i (a e),fun i j => ?_,fun i => ?_⟩
  · exact (a.sum_comp (fun e => star (z i e) ⬝ᵥ z j e)).trans (hg i j)
  exact (a.sum_comp (fun e => vecProj (z i e))).trans (hy i)

end FixedCatalystBridge

