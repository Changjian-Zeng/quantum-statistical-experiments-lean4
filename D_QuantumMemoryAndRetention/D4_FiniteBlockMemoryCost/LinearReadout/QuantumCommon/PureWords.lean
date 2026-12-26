import QuantumCommon.SupportInit

/-! Pairwise nonorthogonal pure vectors yield a nonzero scalar for
every compressed word, in arbitrary dimension and on any label type. -/
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder
variable {σ : Type} {a : ℕ} {v : σ → Fin a → ℂ}

theorem pure_proj_psd (v : σ → Fin a → ℂ) (i : σ) :
    (vecProj (v i)).PosSemidef :=
  vecProj_posSemidef _

theorem pure_orth_proj (hu : ∀ i, star (v i) ⬝ᵥ v i = 1) (i : σ) :
    IsOrthProj (vecProj (v i)) := by
  refine ⟨vecProj_isHermitian _,?_⟩
  rw [vecProj,vecMulVec_mul_vecMulVec,vecMulVec_smul,hu,one_smul]

theorem pure_proj_ne_zero (hu : ∀ i, star (v i) ⬝ᵥ v i = 1) (i : σ) :
    vecProj (v i) ≠ 0 := by
  have he : (vecProj (v i)).trace = 1 := by
    rw [← hu i]
    simp only [Matrix.trace,Matrix.diag,vecProj_apply,dotProduct,Pi.star_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  intro h
  rw [h,trace_zero] at he
  exact zero_ne_one he

theorem pure_layer (hu : ∀ i, star (v i) ⬝ᵥ v i = 1) (i : σ) :
    (vecProj (v i)).IsHermitian ∧ vecProj (v i) * vecProj (v i) = vecProj (v i) ∧
      ∃ A, vecProj (v i) * A = vecProj (v i) :=
  ⟨(pure_orth_proj hu i).1,(pure_orth_proj hu i).2,1,mul_one _⟩

theorem pure_word_pair (hn : ∀ i j, star (v i) ⬝ᵥ v j ≠ 0) (i j : σ) (l : List σ) :
    ∃ c : ℂ, c ≠ 0 ∧
      vecProj (v i) * (l.map (fun t => vecProj (v t))).prod * vecProj (v j) =
        c • vecMulVec (v i) (star (v j)) := by
  induction l generalizing i with
  | nil =>
    refine ⟨_,hn i j,?_⟩
    rw [List.map_nil,List.prod_nil,mul_one,vecProj,vecProj,
      vecMulVec_mul_vecMulVec,vecMulVec_smul]
  | cons t l ih =>
    obtain ⟨c,hc,he⟩ := ih t
    refine ⟨c * (star (v i) ⬝ᵥ v t),mul_ne_zero hc (hn i t),?_⟩
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,he,Matrix.mul_smul,
      vecProj,vecMulVec_mul_vecMulVec,vecMulVec_smul,mul_smul]

theorem pure_scalar_words (hn : ∀ i j, star (v i) ⬝ᵥ v j ≠ 0) (i : σ) :
    scalarWords (fun j => vecProj (v j)) (vecProj (v i)) :=
  fun l => pure_word_pair hn i i l

end QuantumCommon
