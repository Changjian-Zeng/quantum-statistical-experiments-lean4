import QuantumCommon.PairedBranch

/-! Lower bounds from four independent frames carrying a common action. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {ι τ : Type} [Fintype ι] [Fintype τ]
    {V : Fin 4 → Matrix ι τ ℂ} {K : Matrix ι ι ℂ} {B : Matrix τ τ ℂ}

/-- The rank of the common restriction contributes once per frame. -/
theorem power_branch_rank {q : ℂ}
    (hi : ∀ x : Fin 4 → τ → ℂ, (∑ i, V i *ᵥ x i) = 0 → ∀ i, x i = 0)
    (hr : ∀ i, q • (K * V i) = V i * B) : 4 * B.rank ≤ K.rank := by
  let W := LinearMap.range B.mulVecLin
  let f : (Fin 4 → W) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x => ∑ i, V i *ᵥ (x i).val
      map_add' := by
        intro x y
        simp only [Pi.add_apply, Submodule.coe_add, Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, Submodule.coe_smul, Matrix.mulVec_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hi' : Function.Injective f := by
    intro x y he
    have h : f (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hz := hi (fun i => ((x - y) i).val) h
    apply sub_eq_zero.mp
    exact funext fun i => Subtype.ext (hz i)
  have hle : LinearMap.range f ≤ LinearMap.range K.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (∑ i, V i *ᵥ (x i).val) ∈ LinearMap.range K.mulVecLin
    apply Submodule.sum_mem
    intro i _
    obtain ⟨v, hv⟩ := (x i).property
    rw [mulVecLin_apply] at hv
    refine ⟨q • (V i *ᵥ v), ?_⟩
    rw [mulVecLin_apply, mulVec_smul, mulVec_mulVec, ← smul_mulVec, hr,
      ← mulVec_mulVec, hv]
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi', Module.finrank_pi_fintype] at hdim
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdim
  exact hdim

theorem power_branch_nonzero (hb : B ≠ 0) : 1 ≤ B.rank := by
  have hz : B.rank ≠ 0 := by
    intro h
    have he : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    have hz (v) : B *ᵥ v = 0 := by
      have hv : B *ᵥ v ∈ LinearMap.range B.mulVecLin := ⟨v, rfl⟩
      rwa [he, Submodule.mem_bot] at hv
    classical
    exact hb (Matrix.ext_of_mulVec_single fun i => by rw [hz, zero_mulVec])
  exact Nat.pos_of_ne_zero hz

/-- A nonzero invariant line would force the two involutions to commute
on that line, contradicting anticommutation. -/
theorem power_branch_odd [DecidableEq τ] {F Z : Matrix τ τ ℂ} (hb : B ≠ 0)
    (hf : F * F = 1) (hz : Z * Z = 1) (ha : F * Z = -(Z * F))
    (hbf : B * F = F * B) (hbz : B * Z = Z * B) : 2 ≤ B.rank := by
  by_contra! hr
  obtain ⟨x, hx⟩ : ∃ x, B *ᵥ x ≠ 0 := by
    by_contra! h
    exact hb (Matrix.ext_of_mulVec_single fun i => by rw [h, zero_mulVec])
  let v := B *ᵥ x
  have he : Submodule.span ℂ {v} = LinearMap.range B.mulVecLin := by
    have hle : Submodule.span ℂ {v} ≤ LinearMap.range B.mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ rfl
      exact ⟨x, rfl⟩
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hdim : Module.finrank ℂ (Submodule.span ℂ {v}) ≠ 0 := by
      intro h
      have hv : v ∈ Submodule.span ℂ {v} := Submodule.subset_span (Set.mem_singleton v)
      rw [Submodule.finrank_eq_zero.mp h, Submodule.mem_bot] at hv
      exact hx hv
    have hm := Submodule.finrank_mono hle
    change Module.finrank ℂ (Submodule.span ℂ {v}) ≤ B.rank at hm
    change Module.finrank ℂ (Submodule.span ℂ {v}) = B.rank
    omega
  have inv (T : Matrix τ τ ℂ) (h : B * T = T * B) : ∃ c : ℂ, c • v = T *ᵥ v := by
    apply Submodule.mem_span_singleton.mp
    rw [he]
    exact ⟨T *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, h, ← mulVec_mulVec]⟩
  obtain ⟨r, hr⟩ := inv F hbf
  obtain ⟨s, hs⟩ := inv Z hbz
  have hh : (F * Z) *ᵥ v = (Z * F) *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hs, ← hr, mulVec_smul, mulVec_smul,
      ← hr, ← hs, smul_smul, smul_smul, mul_comm]
  rw [ha, neg_mulVec] at hh
  have h2 : (2 : ℂ) • ((Z * F) *ᵥ v) = 0 := by
    rw [two_smul]
    exact (congrArg (fun w => w + (Z * F) *ᵥ v) hh.symm).trans (neg_add_cancel _)
  have hv := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  apply hx
  have h := congrArg (fun w => (F * Z) *ᵥ w) hv
  rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc F Z Z, hz, Matrix.mul_one, hf,
    one_mulVec, mulVec_zero] at h
  exact h

end QuantumCommon
