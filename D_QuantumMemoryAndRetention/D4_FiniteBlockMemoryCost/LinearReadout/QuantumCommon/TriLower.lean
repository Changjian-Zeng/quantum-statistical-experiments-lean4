import QuantumCommon.TriData

/-! The three overlapping vectors span the register. A matrix commuting
with all three rows must act on the three vectors by the same scalar. -/
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz

private theorem tri_apply (i : Fin 3) (x : Fin 3 → ℂ) :
    vecProj (triVec i) *ᵥ x = (star (triVec i) ⬝ᵥ x) • triVec i := by
  rw [vecProj,Matrix.vecMulVec_mulVec]
  ext j
  exact mul_comm _ _

private theorem tri_spanning {A : Matrix (Fin 3) (Fin 3) ℂ} {c : ℂ}
    (h : ∀ i, A *ᵥ triVec i = c • triVec i) : A = c • 1 := by
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => triVec j i
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if i = j then -(2:ℂ)⁻¹ else (2:ℂ)⁻¹
  have hv : V * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V,B,Matrix.mul_apply,Fin.sum_univ_succ,triVec,Matrix.one_apply]
  have he : A * V = c • V := Matrix.ext fun i j => congrFun (h j) i
  calc
    A = A * (V * B) := by rw [hv,mul_one]
    _ = c • 1 := by rw [← Matrix.mul_assoc,he,Matrix.smul_mul,hv]

theorem tri_comm_scalar {A : Matrix (Fin 3) (Fin 3) ℂ} (ha : A ∈ rowComm triX) :
    ∃ c : ℂ, A = c • 1 := by
  have hp (i : Fin 3) : A * vecProj (triVec i) = vecProj (triVec i) * A := by
    have h := ha i
    rw [triX,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
      mul_one,one_mul] at h
    exact add_left_cancel (smul_right_injective (Matrix (Fin 3) (Fin 3) ℂ) (inv_ne_zero (by norm_num : (5:ℂ) ≠ 0)) h)
  let e : Fin 3 → ℂ := Pi.single 1 1
  have he : vecProj (triVec 0) *ᵥ e = triVec 0 := by
    rw [tri_apply]
    simp [e,dotProduct,Fin.sum_univ_succ,triVec]
  let c := star (triVec 0) ⬝ᵥ (A *ᵥ e)
  have h0 : A *ᵥ triVec 0 = c • triVec 0 := by
    calc
      _ = A *ᵥ (vecProj (triVec 0) *ᵥ e) := by rw [he]
      _ = _ := by rw [mulVec_mulVec,hp,← mulVec_mulVec,tri_apply]
  refine ⟨c,tri_spanning (fun i => ?_)⟩
  by_cases hi : i = 0
  · exact hi.symm ▸ h0
  have h1 : vecProj (triVec i) *ᵥ triVec 0 = triVec i := by
    have hs : star (triVec i) ⬝ᵥ triVec 0 = 1 := by
      fin_cases i
      · exact (hi rfl).elim
      · norm_num [dotProduct,Fin.sum_univ_succ,triVec]
      · norm_num [dotProduct,Fin.sum_univ_succ,triVec]
    rw [tri_apply,hs,one_smul]
  calc
    _ = A *ᵥ (vecProj (triVec i) *ᵥ triVec 0) := by rw [h1]
    _ = _ := by rw [mulVec_mulVec,hp,← mulVec_mulVec,h0,mulVec_smul,h1]

theorem tri_minimal_one : IsMinProjIn (rowComm triX) 1 := by
  refine ⟨⟨fun i => by rw [one_mul,mul_one],by simp,one_mul _⟩,one_ne_zero,?_⟩
  intro P hp hn _
  obtain ⟨c,hc⟩ := tri_comm_scalar hp.1
  have h : c • P = (1:ℂ) • P := by
    calc
      c • P = (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * P := by rw [Matrix.smul_mul,one_mul]
      _ = _ := by rw [← hc,hp.2.2,one_smul]
  have he : c = 1 := smul_left_injective ℂ hn h
  rw [hc,he,one_smul]

end QuantumCommon
