import QuantumCommon.CenterReach

/-! A coupling witness can be chosen as a short monomial in the catalyst
states. Until the first successful product, the growing reachable space is
trapped inside the kernel of the detecting state. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz Module
open scoped ComplexOrder
variable {h d : ℕ} {K : Experiment h d} {i j : Fin h} {n : ℕ}

noncomputable def centerWordSpace (K : Experiment h d) (j : Fin h) (n : ℕ) :
    Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ {v | ∃ w : List (Fin h), w.length ≤ n ∧
    ∃ u : Fin d → ℂ, v = (w.map K).prod *ᵥ (K j *ᵥ u)}

theorem center_word_range (K : Experiment h d) (j : Fin h) (n : ℕ) :
    LinearMap.range (K j).mulVecLin ≤ centerWordSpace K j n := by
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨[],Nat.zero_le _,x,by simp⟩

theorem center_word_mono (K : Experiment h d) (j : Fin h) (n : ℕ) :
    centerWordSpace K j n ≤ centerWordSpace K j (n+1) := by
  apply Submodule.span_mono
  rintro v ⟨w,hw,u,he⟩
  exact ⟨w,Nat.le_succ_of_le hw,u,he⟩

theorem center_word_step (t : Fin h) {v : Fin d → ℂ} (hv : v ∈ centerWordSpace K j n) :
    K t *ᵥ v ∈ centerWordSpace K j (n+1) := by
  unfold centerWordSpace at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,u,rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨t :: w,by simpa using hw,u,?_⟩
    simp only [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec]
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem center_word_kernel
    (hz : ∀ w : List (Fin h), w.length ≤ n → K i * (w.map K).prod * K j = 0) :
    centerWordSpace K j n ≤ LinearMap.ker (K i).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,u,rfl⟩
  change K i *ᵥ ((w.map K).prod *ᵥ (K j *ᵥ u)) = 0
  rw [Matrix.mulVec_mulVec _ (K i),
    Matrix.mulVec_mulVec,hz w hw,Matrix.zero_mulVec]

theorem center_word_growth (hk : IsValidExperiment K)
    (hc : ∃ B ∈ starGenSet K, K i * B * K j ≠ 0)
    (hz : centerWordSpace K j n ≤ LinearMap.ker (K i).mulVecLin) :
    centerWordSpace K j n < centerWordSpace K j (n+1) := by
  refine lt_of_le_of_ne (center_word_mono _ _ _) ?_
  intro he
  obtain ⟨Q,hQ,hm,hf⟩ := center_projection (centerWordSpace K j n)
  have herm (t : Fin h) : (K t).IsHermitian := ((center_valid_iff K).mp hk t).1.isHermitian
  have hQK : Q ∈ starCommutant (starGenSet K) := by
    apply mem_starCommutant_starGen_of_hermitian K herm
    intro t
    have e : Q * (K t * Q) = K t * Q := by
      apply Matrix.ext_of_mulVec_single
      intro k
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec _ (K t) Q]
      apply hf
      rw [he]
      exact center_word_step t (hm _)
    have h' := congrArg Matrix.conjTranspose e
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hQ,(herm t).eq,Matrix.mul_assoc,e] at h'
    exact h'.symm
  have hi : K i * Q = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
    exact hz (hm _)
  have hj : Q * K j = K j := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec]
    exact hf _ (center_word_range _ _ _ ⟨_,rfl⟩)
  obtain ⟨B,hB,hne⟩ := hc
  apply hne
  calc
    _ = K i * B * (Q * K j) := by rw [hj]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (K i) B Q,← hQK B hB,
                    ← Matrix.mul_assoc,hi,Matrix.zero_mul,Matrix.zero_mul]

theorem center_word_dim (hk : IsValidExperiment K)
    (hc : ∃ B ∈ starGenSet K, K i * B * K j ≠ 0)
    (hz : centerWordSpace K j n ≤ LinearMap.ker (K i).mulVecLin) :
    (K j).rank + n ≤ finrank ℂ (centerWordSpace K j n) := by
  induction n with
  | zero => exact Submodule.finrank_mono (center_word_range K j 0)
  | succ n ih =>
    have hn := (center_word_mono K j n).trans hz
    exact Nat.succ_le_of_lt ((ih hn).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (center_word_growth hk hc hn)))

theorem center_word_star (K : Experiment h d) (w : List (Fin h)) :
    (w.map K).prod ∈ starGenSet K := by
  induction w with
  | nil => exact StarGen.one
  | cons t w ih =>
    rw [List.map_cons,List.prod_cons]
    exact StarGen.mul (.gen t) ih

theorem center_short_word (hk : IsValidExperiment K) (i j : Fin h) :
    (∃ B ∈ starGenSet K, K i * B * K j ≠ 0) ↔
    ∃ w : List (Fin h), w.length ≤ d + 1 - ((K i).rank + (K j).rank) ∧
      K i * (w.map K).prod * K j ≠ 0 := by
  refine ⟨fun hc => ?_,fun ⟨w,_,hn⟩ => ⟨_,center_word_star K w,hn⟩⟩
  by_contra! hh
  have hz := center_word_kernel hh
  have hs := (center_word_dim hk hc hz).trans (Submodule.finrank_mono hz)
  have hd := (K i).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at hd
  change (K i).rank + _ = d at hd
  omega

theorem center_bounded_word (hk : IsValidExperiment K) (i j : Fin h) :
    (∃ B ∈ starGenSet K, K i * B * K j ≠ 0) ↔
    ∃ w : List (Fin h), w.length ≤ d - (K j).rank ∧ K i * (w.map K).prod * K j ≠ 0 := by
  refine ⟨fun hc => ?_,fun ⟨w,_,hn⟩ => ⟨_,center_word_star K w,hn⟩⟩
  obtain ⟨w,hle,hn⟩ := (center_short_word hk i j).mp hc
  have hr : (K i).rank ≠ 0 := by
    intro h0
    have he : LinearMap.range (K i).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hz : K i = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro t
      rw [Matrix.zero_mulVec]
      have hm : K i *ᵥ Pi.single t 1 ∈ LinearMap.range (K i).mulVecLin := ⟨_,rfl⟩
      rwa [he,Submodule.mem_bot] at hm
    exact hn (by simp [hz])
  exact ⟨w,by omega,hn⟩

end QuantumCommon
