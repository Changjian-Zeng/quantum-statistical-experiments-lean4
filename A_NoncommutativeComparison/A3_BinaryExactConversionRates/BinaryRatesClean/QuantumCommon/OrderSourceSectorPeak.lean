import QuantumCommon.OrderSourceSectorBase

/-! The entire top eigenspace projection repairs the positive spectral gap. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A V : Sq I}

private theorem sector_diag_const (hv : V * Vᴴ = 1) (r : ℝ) :
    (r : ℂ) • (1 : Sq I) = sectorDiag V (fun _ => r) := by
  have hu : sectorDiag V (fun _ => 1) = 1 := by
    simp [sectorDiag,realDiag,hv]
  calc
    _ = (r : ℂ) • sectorDiag V (fun _ => 1) := congrArg ((r : ℂ) • ·) hu.symm
    _ = _ := by rw [sector_diag_smul]; simp

private theorem sector_diag_gap (V : Sq I) (c δ : ℝ) (f u : I → ℝ)
    (h : ∀ i, δ ≤ c - f i + u i) :
    (sectorDiag V (fun _ => c) - sectorDiag V f + sectorDiag V u -
      sectorDiag V (fun _ => δ)).PosSemidef := by
  have he : sectorDiag V (fun _ => c) - sectorDiag V f + sectorDiag V u =
      sectorDiag V (fun i => c - f i + u i) := by
    unfold sectorDiag realDiag
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub,
      ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    simp only [Complex.ofReal_add,Complex.ofReal_sub]
  rw [he]
  exact mask_difference V _ _ h

theorem sector_peak (ha : A.PosSemidef) (hne : A ≠ 0) :
    ∃ (U : Sq I) (c δ : ℝ), U.PosSemidef ∧ U*U=U ∧ U ≠ 0 ∧
      0 < c ∧ 0 < δ ∧ A*U=(c:ℂ)•U ∧ ((c:ℂ)•(1:Sq I)-A).PosSemidef ∧
      (((c:ℂ)•(1:Sq I)-A)+U-(δ:ℂ)•(1:Sq I)).PosSemidef := by
  obtain ⟨V,f,hv,hw,hf,ea⟩ := sector_data ha
  have hex : ∃ i, 0 < f i := by
    by_contra! h
    have hz : f = fun _ => 0 := funext fun i => le_antisymm (h i) (hf i)
    exact hne (by rw [ea,hz]; simp [sectorDiag,realDiag])
  obtain ⟨j,hj⟩ := hex
  have hn : (Finset.univ : Finset I).Nonempty := ⟨j,Finset.mem_univ _⟩
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ f hn
  let c := f k
  have hc : 0 < c := hj.trans_le (hmax j (Finset.mem_univ _))
  have ht (i) : f i ≤ c := hmax i (Finset.mem_univ _)
  let u i : ℝ := if f i = c then 1 else 0
  have hu (i) : 0 ≤ u i := by unfold u; split <;> norm_num
  let g i := c - f i + u i
  have hg (i) : 0 < g i := by
    rcases (ht i).eq_or_lt with hi | hi
    · simp [g,u,hi]
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hi) (hu i)
  obtain ⟨l,_,hmin⟩ := Finset.exists_min_image Finset.univ g hn
  refine ⟨sectorDiag V u, c, g l, mask_positive V u hu, ?_, ?_, hc, hg l, ?_, ?_, ?_⟩
  · rw [sector_diag_mul hv, show (fun i => u i * u i) = u by
      funext i; unfold u; split <;> simp]
  · intro hz
    have hdiag : Vᴴ * sectorDiag V u * V = realDiag u := by
      unfold sectorDiag
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
        Matrix.mul_assoc, hv, Matrix.mul_one]
    rw [hz,Matrix.mul_zero,Matrix.zero_mul] at hdiag
    have he := congrArg (fun M : Sq I => M k k) hdiag
    simp [realDiag,u,c] at he
  · rw [ea,sector_diag_mul hv,sector_diag_smul]
    congr 1
    funext i
    by_cases hi : f i = c <;> simp [u,hi]
  · rw [ea,sector_diag_const hw c]
    exact mask_difference V _ _ ht
  · rw [ea,sector_diag_const hw c,sector_diag_const hw (g l)]
    exact sector_diag_gap V c (g l) f u (fun i => hmin i (Finset.mem_univ _))

end QuantumCommon
