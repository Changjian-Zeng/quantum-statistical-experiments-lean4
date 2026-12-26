import QuantumCommon.SupportInit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Y : Fin 4 → Matrix ι ι ℂ} {v : Fin 4 → ι → ℂ}

omit [DecidableEq ι] [Nonempty ι] in
private theorem linked_independent
    (hv : v 0 ≠ 0)
    (h : ∀ i j : Fin 4, Y i *ᵥ v j = (if i = j then (9:ℂ) else 1) • v i) :
    LinearIndependent ℂ v := by
  have hn (i : Fin 4) : v i ≠ 0 := by
    intro he
    have hn' := h 0 i
    rw [he,mulVec_zero] at hn'
    exact (smul_ne_zero (show (if (0:Fin 4) = i then (9:ℂ) else 1) ≠ 0 by
      split <;> norm_num) hv) hn'.symm
  rw [Fintype.linearIndependent_iff]
  intro c hz
  have hs (i : Fin 4) : (∑ j, c j * (if i = j then (9:ℂ) else 1)) = 0 := by
    have H := congrArg (Y i).mulVecLin hz
    rw [map_sum,map_zero] at H
    simp only [map_smul,mulVecLin_apply,h,smul_smul,← Finset.sum_smul] at H
    exact (smul_eq_zero.mp H).resolve_right (hn i)
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  norm_num [Fin.sum_univ_succ] at h0 h1 h2 h3
  intro t
  fin_cases t
  · change c 0 = 0
    linear_combination (11*h0-h1-h2-h3)/96
  · change c 1 = 0
    linear_combination (11*h1-h0-h2-h3)/96
  · change c 2 = 0
    linear_combination (11*h2-h0-h1-h3)/96
  · change c 3 = 0
    linear_combination (11*h3-h0-h1-h2)/96

theorem linked_lower (hy : ∀ i, (Y i).PosSemidef) (hv : v 0 ≠ 0)
    (h : ∀ i j : Fin 4, ((36:ℂ) • Y i) *ᵥ v j = (if i = j then (9:ℂ) else 1) • v i)
    (hm : ViaMemory k Y Y) : 4 ≤ k := by
  obtain ⟨r,L,hs,hr,_,_,hc⟩ := memory_projections Y hy hm
  obtain ⟨t,ht⟩ : ∃ t, L t *ᵥ v 0 ≠ 0 := by
    by_contra! hz
    have he : (∑ j, L j) *ᵥ v 0 = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => hz j
    rw [hs,one_mulVec] at he
    exact hv he
  let w := fun i => L t *ᵥ v i
  have hi : LinearIndependent ℂ w := by
    apply linked_independent (Y := fun i => (36:ℂ) • Y i) ht
    intro i j
    have he : ((36:ℂ) • Y i) * L t = L t * ((36:ℂ) • Y i) := by
      rw [Matrix.smul_mul,Matrix.mul_smul,hc]
    unfold w
    rw [mulVec_mulVec,he,← mulVec_mulVec,h,mulVec_smul]
  let g : Fin 4 → LinearMap.range (L t).mulVecLin := fun i => ⟨w i,v i,rfl⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp (LinearMap.range (L t).mulVecLin).subtype hi
  exact (show 4 ≤ (L t).rank from hg.fintype_card_le_finrank).trans (hr t)

end QuantumCommon
