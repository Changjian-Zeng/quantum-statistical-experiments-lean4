import QuantumCommon.OrbitPhysical

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
variable {ι σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] {k : ℕ}

/-- A common unitary change of basis preserves the branch bound. -/
theorem rankExact_unitary (X : σ → Matrix ι ι ℂ) (V : Matrix ι ι ℂ)
    (hv : Vᴴ * V = 1) (h : RankExact k X X) :
    RankExact k (fun i => Vᴴ * X i * V) (fun i => Vᴴ * X i * V) := by
  obtain ⟨Φ, hr, hx⟩ := h
  have hv' : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  let L := fun j => Vᴴ * Φ.kraus j * V
  have ht : ∑ j, (L j)ᴴ * L j = 1 := by
    calc
      _ = Vᴴ * (∑ j, (Φ.kraus j)ᴴ * Φ.kraus j) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [L, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V Vᴴ, hv', Matrix.one_mul]
      _ = 1 := by rw [Φ.trace_preserving, Matrix.mul_one, hv]
  let Ψ : CPTPMap ι ι := { krausLen := Φ.krausLen, kraus := L, trace_preserving := ht }
  refine ⟨Ψ, fun j => (memory_factor_rank Vᴴ (Φ.kraus j) V).trans (hr j), ?_⟩
  intro i
  calc
    _ = Vᴴ * Φ.apply (X i) * V := by
      rw [CPTPMap.apply, CPMap.apply, CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Ψ, L, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, hv', Matrix.one_mul,
        ← Matrix.mul_assoc V Vᴴ, hv', Matrix.one_mul]
    _ = _ := by rw [hx i]

omit [DecidableEq ι] in
private theorem orbit_gram_pos (K : τ → Matrix ι ι ℂ)
    (hn : ∀ x : ι → ℂ, x ≠ 0 → ∃ t, K t *ᵥ x ≠ 0) :
    (∑ t, (K t)ᴴ * K t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (Matrix.posSemidef_sum _ fun t _ => posSemidef_conjTranspose_mul_self (K t)).isHermitian
  intro x hx
  obtain ⟨t, ht⟩ := hn x hx
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp only [← mulVec_mulVec, dotProduct_mulVec _ (Matrix.conjTranspose _),
    vecMul_conjTranspose, star_star]
  exact Finset.sum_pos' (fun i _ => dotProduct_star_self_nonneg _)
    ⟨t, Finset.mem_univ t, dotProduct_star_self_pos_iff.mpr ht⟩

private theorem orbit_sqrt_commute {A B : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hc : Commute A B) : Commute (CFC.sqrt A) B := by
  rw [CFC.sqrt_eq_real_sqrt A ha.nonneg]
  exact hc.cfcₙ (by rwa [Matrix.star_eq_conjTranspose, ha.isHermitian.eq]) Real.sqrt

private theorem orbit_inverse_root {S : Matrix ι ι ℂ} (hp : S.PosDef) :
    ∃ B : Matrix ι ι ℂ, Bᴴ * S * B = 1 ∧
      ∀ X : Matrix ι ι ℂ, Commute S X → Commute B X := by
  let A := CFC.sqrt S
  have ha : A * A = S := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hp.isUnit
  rw [← ha, Matrix.det_mul] at hd
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => hd.ne_zero (by rw [h, zero_mul])
  have hh : Aᴴ = A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hab := Matrix.mul_nonsing_inv A hu
  have hba := Matrix.nonsing_inv_mul A hu
  refine ⟨A⁻¹, ?_, ?_⟩
  · rw [conjTranspose_nonsing_inv, hh, ← ha, ← Matrix.mul_assoc A⁻¹, hba, Matrix.one_mul, hab]
  · intro X hc
    have hx : A * X = X * A := orbit_sqrt_commute hp.posSemidef hc
    have h := congrArg (fun M => A⁻¹ * M * A⁻¹) hx.symm
    change A⁻¹ * X = X * A⁻¹
    simpa only [Matrix.mul_assoc, hab, Matrix.mul_one, ← Matrix.mul_assoc A⁻¹ A, hba,
      Matrix.one_mul] using h

private theorem orbit_hermitian_branches (X : σ → Matrix ι ι ℂ)
    (L : τ → Matrix ι ι ℂ) (hl : ∀ t, (L t).IsHermitian)
    (ht : ∑ t, (L t)ᴴ * L t = 1) (hr : ∀ t, (L t).rank ≤ k)
    (hc : ∀ t i, Commute (L t) (X i)) : RankExact k X X := by
  let e := (Fintype.equivFin τ).symm
  have hu : ∑ t, (L (e t))ᴴ * L (e t) = 1 :=
    (Fintype.sum_equiv e _ (fun t => (L t)ᴴ * L t) (fun _ => rfl)).trans ht
  let Φ : CPTPMap ι ι :=
    { krausLen := Fintype.card τ, kraus := fun j => L (e j), trace_preserving := hu }
  refine ⟨Φ, fun j => hr (e j), ?_⟩
  intro i
  calc
    _ = X i * (∑ t, (L (e t))ᴴ * L (e t)) := by
      rw [CPTPMap.apply, CPMap.apply, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change L (e j) * X i * (L (e j))ᴴ = _
      rw [(hl _).eq, (hc _ _).eq, Matrix.mul_assoc]
    _ = X i := by rw [hu, Matrix.mul_one]

/-- Low-rank operators in the common commutant with trivial joint kernel
give an exact channel. Taking positive square roots after normalizing the
effects gives both trace preservation and unitality. -/
theorem rankExact_normalize (X : σ → Matrix ι ι ℂ) (K : τ → Matrix ι ι ℂ)
    (hn : ∀ x : ι → ℂ, x ≠ 0 → ∃ t, K t *ᵥ x ≠ 0)
    (hr : ∀ t, (K t).rank ≤ k) (hx : ∀ i, (X i).IsHermitian)
    (hc : ∀ t i, K t * X i = X i * K t) : RankExact k X X := by
  let S := ∑ t, (K t)ᴴ * K t
  have hstar (A : Matrix ι ι ℂ) (i : σ) (h : Commute A (X i)) :
      Commute Aᴴ (X i) := by
    change Aᴴ * X i = X i * Aᴴ
    simpa only [conjTranspose_mul, (hx i).eq] using congrArg Matrix.conjTranspose h.eq.symm
  have hs (i : σ) : Commute S (X i) := by
    change S * X i = X i * S
    unfold S
    rw [Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    exact (hstar _ i (hc t i)).mul_left (hc t i)
  obtain ⟨B, hb, hbc⟩ := orbit_inverse_root (orbit_gram_pos K hn)
  let D := fun t => K t * B
  let E := fun t => (D t)ᴴ * D t
  let L := fun t => CFC.sqrt (E t)
  have he (t : τ) : (E t).PosSemidef := posSemidef_conjTranspose_mul_self _
  have hl (t : τ) : (L t).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hh (t : τ) : (L t)ᴴ * L t = E t := by
    rw [(hl t).eq]
    exact CFC.sqrt_mul_sqrt_self _ (he t).nonneg
  apply orbit_hermitian_branches X L hl
  · calc
      _ = Bᴴ * S * B := by
        unfold S
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        rw [hh]
        simp only [E, D, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := hb
  · intro t
    calc
      _ = ((L t)ᴴ * L t).rank := (Matrix.rank_conjTranspose_mul_self _).symm
      _ = (D t).rank := by rw [hh]; exact Matrix.rank_conjTranspose_mul_self _
      _ ≤ (K t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ k := hr t
  · intro t i
    have hd : Commute (D t) (X i) :=
      Commute.mul_left (hc t i) (hbc _ (hs i))
    exact orbit_sqrt_commute (he t) ((hstar _ i hd).mul_left hd)

end QuantumCommon
