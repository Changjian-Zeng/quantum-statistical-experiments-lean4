import QuantumCommon.PureCorner
import QuantumCommon.TapCorner
import QuantumCommon.OrbitFreqPure

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {β : Type} [Fintype β] [Fintype σ] [Nonempty σ]

private theorem bell_mul {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    vecProj x *ᵥ y = (star x ⬝ᵥ y) • x := by
  rw [vecProj,Matrix.vecMulVec_mulVec]
  ext j
  exact mul_comm _ _

theorem bell_block_bound [NeZero d] (hx : ∀ i, (X i).PosSemidef)
    (v : β → σ → Fin d → ℂ) (c : ℂ)
    (hv : ∀ b t, b ≠ t → ∀ i j, star (v b i) ⬝ᵥ v t j = 0)
    (hs : ∀ i, X i = c • (∑ b, vecProj (v b i)))
    (he : IsMinProjIn (rowComm X) E) : E.rank ≤ Fintype.card σ := by
  classical
  by_cases ha : ∀ b i, E *ᵥ v b i = 0
  · refine (dormant_block he ?_).trans Fintype.card_pos
    intro i
    rw [← he.1.1 i,hs,Matrix.mul_smul,Matrix.mul_sum]
    have gz (b) : E * vecProj (v b i) = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec,bell_mul,mulVec_smul,ha,smul_zero,zero_mulVec]
    simp only [gz,Finset.sum_const_zero,smul_zero]
  push Not at ha
  obtain ⟨b,i,hi⟩ := ha
  let u := fun j => E *ᵥ v b j
  let M := Submodule.span ℂ (Set.range u)
  have stable (t j) : ∃ z : ℂ, X t *ᵥ u j = z • u t := by
    refine ⟨c * (star (v b t) ⬝ᵥ v b j),?_⟩
    unfold u
    rw [mulVec_mulVec,← he.1.1 t,← mulVec_mulVec,hs,smul_mulVec,sum_mulVec,
      Finset.sum_eq_single b]
    · rw [bell_mul,mulVec_smul,mulVec_smul,mul_smul]
    · intro e _ heb
      rw [bell_mul,hv e b heb,zero_smul]
    · simp
  have hsub (l : List σ) : tapWord X l (u i) ∈ M := by
    induction l with
    | nil => exact Submodule.subset_span ⟨i,rfl⟩
    | cons t l ih =>
      rw [tapWord]
      generalize tapWord X l (u i) = y at ih ⊢
      unfold M at ih ⊢
      induction ih using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        obtain ⟨z,hz⟩ := stable t j
        rw [hz]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)
      | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mulVec_add]; exact Submodule.add_mem _ hy hz
      | smul r y _ hy => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hy
  have hf : E *ᵥ u i = u i := by unfold u; rw [mulVec_mulVec,he.1.2.2]
  have hle : LinearMap.range E.mulVecLin ≤ M := by
    rw [tap_range_eq (fun i => (hx i).isHermitian) he hi hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact hsub l
  exact (Submodule.finrank_mono hle).trans (finrank_range_le_card u)

end QuantumCommon
