import QuantumCommon.TriData

/-! Two labels already force a quantum register of dimension at least two. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker

theorem tri_noncommute : triX 0 * triX 1 ≠ triX 1 * triX 0 := by
  intro h
  have hh := congrArg (fun A => A 0 1) h
  norm_num [triX,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_succ,
    vecProj_apply,Matrix.one_apply,triVec] at hh

private def triOnce : (Fin 3 × Fin 3) ≃ ((Fin 1 → Fin 3) × Fin 3) where
  toFun x := (fun _ => x.1,x.2)
  invFun x := (x.1 0,x.2)
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      exact congrArg x.1 (Subsingleton.elim 0 i)
    · rfl

private theorem tri_once (A D : Matrix (Fin 3) (Fin 3) ℂ) :
    reindex triOnce triOnce (A ⊗ₖ D) = tensorPowerMat A 1 ⊗ₖ D := by
  ext i j
  simp only [reindex_apply,kroneckerMap_apply,tensorPowerMat_apply,Fin.prod_univ_one]
  rfl

theorem tri_pair_lower {k : ℕ} (hx : ∀ i, (triX i).PosDef)
    (ht : ∀ i, (triX i).trace = 1) (hd : QuantumCat.IsPairwiseNonOrthogonal triD)
    (h : ViaMemory k (fun i => triX i ⊗ₖ triD i) (fun i => triX i ⊗ₖ triD i)) :
    2 ≤ k := by
  let f : Fin 2 → Fin 3 := Fin.castSucc
  let X := triX ∘ f
  let D := triD ∘ f
  have hv : QuantumCat.IsPairwiseNonOrthogonal D :=
    ⟨hd.1,fun i => hd.2.1 (f i),fun i j => hd.2.2 (f i) (f j)⟩
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp h
  have h2 : RankExact k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
    ⟨Φ,hr,fun i => hΦ (f i)⟩
  have h3 := (rankExact_reindex triOnce _).mp h2
  simp only [tri_once] at h3
  exact noncommuting_catalyst_rank (n := 1) X (fun i => hx (f i)) (fun i => ht (f i))
    tri_noncommute D hv h3

end QuantumCommon
