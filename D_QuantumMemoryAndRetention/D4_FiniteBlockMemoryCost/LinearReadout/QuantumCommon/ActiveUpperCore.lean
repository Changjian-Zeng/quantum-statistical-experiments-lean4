import QuantumCommon.PairedBranch
import QuantumCommon.WeightTensor

/-! Resolve each auxiliary summand with the instrument for the labels
active on that summand. Only the largest branch rank is charged. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder
variable {σ : Type} {d a k b : ℕ} [NeZero d] [NeZero a]
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}

theorem active_upper_cover (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (hb : blockBound b D)
    (hcov : ∀ E, IsMinProjIn (rowComm D) E →
      ViaMemory k (fun i : {s // D s * E ≠ 0} => X i.val)
                  (fun i : {s // D s * E ≠ 0} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) := by
  classical
  obtain ⟨S⟩ := exists_starSubalgSkeleton (NeZero.pos a)
    (rowComm_subalg (fun i => (hd i).isHermitian))
  have branch (j : Fin S.m) : ∃ m, ∃ L : Fin m → Matrix (Fin d) (Fin d) ℂ,
      (∑ t, L t) = 1 ∧ (∀ t, (L t).rank ≤ k) ∧
      ∀ t i, D i * S.p j ≠ 0 → L t * X i = X i * L t := by
    obtain ⟨m,L,hs,hr,_,_,hc⟩ := memory_projections
      (fun i : {s // D s * S.p j ≠ 0} => X i.val) (fun i => hx i.val) (hcov _ (S.p_min j))
    exact ⟨m,L,hs,hr,fun t i hi => hc t ⟨i,hi⟩⟩
  choose m L hs hr hc using branch
  let T : (Σ j, Fin (m j)) → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ :=
    fun p => L p.1 p.2 ⊗ₖ S.p p.1
  have hu : (∑ p, T p) = 1 := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ j, (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ S.p j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hs j]
        ext x y
        simp only [T,Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
      _ = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (∑ j, S.p j) := by
        ext x y
        simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
      _ = 1 := by rw [S.p_sum,one_kronecker_one]
  apply (memory_rank_iff _ _ _).mpr
  apply rankExact_normalize _ T
  · intro x hx'
    by_contra! hz
    have hh : (∑ p, T p) *ᵥ x = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero (fun p _ => hz p)
    rw [hu,one_mulVec] at hh
    exact hx' hh
  · exact fun p => weight_tensor_rank (hr p.1 p.2) (hb _ (S.p_min p.1))
  · exact fun i => ((hx i).kronecker (hd i)).isHermitian
  · rintro ⟨j,t⟩ i
    change (L j t ⊗ₖ S.p j) * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * (L j t ⊗ₖ S.p j)
    rw [← mul_kronecker_mul,← mul_kronecker_mul,(S.p_min j).1.1 i]
    by_cases hi : D i * S.p j = 0
    · rw [hi]
      ext x y
      simp
    · rw [hc j t i hi]

end QuantumCommon
