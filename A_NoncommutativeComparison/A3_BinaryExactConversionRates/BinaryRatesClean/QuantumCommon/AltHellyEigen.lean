import QuantumCommon.AltHellyProject

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I G Z E : Type} [Fintype I] [DecidableEq I]

theorem altSphere_active {A : Sq I} {r : ℝ} (hp : (A - r • (1 : Sq I)).PosSemidef)
    (x : AltSphere I) (he : (star x.val ⬝ᵥ (A *ᵥ x.val)).re = r) :
    A *ᵥ x.val = r • x.val := by
  have hz : (A - r • (1 : Sq I)) *ᵥ x.val = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    apply Complex.ext
    · rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        x.property, Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, he,
        sub_self, Complex.zero_re]
    · exact hp.isHermitian.im_star_dotProduct_mulVec_self x.val
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hz

/-- At the optimum, each selected parameter shares a lowest eigenvector
    across all optimizers, even for the reduced family alone. -/
theorem altDomain_active_shifts [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (u : WinFace X) (v : WinFace Y)
    [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (M : Z → Sq (u.W × v.W) → Sq u.W) (hn : (altDomain u v).Nonempty)
    (hf : ∀ z, Continuous (M z)) (hj : ∀ C, Continuous fun z => M z C)
    (ha : ∀ z C D (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      M z (a • C + b • D) = a • M z C + b • M z D)
    (hm : ∀ C ∈ altDomain u v, ∀ z, (M z C).IsHermitian) :
    ∃ (r : ℝ) (T : Finset Z), T.Nonempty ∧ T.card ≤ altDim u.W v.W ∧
      (∃ C ∈ altDomain u v, ∀ z, (M z C - r • (1 : Sq u.W)).PosSemidef) ∧
      (∀ t : ℝ, (∃ C ∈ altDomain u v, ∀ z ∈ T, (M z C - t • (1 : Sq u.W)).PosSemidef) ↔ t ≤ r) ∧
      ∀ z ∈ T, ∃ e : AltSphere u.W, ∀ C ∈ altDomain u v,
        (∀ s ∈ T, (M s C - r • (1 : Sq u.W)).PosSemidef) → M z C *ᵥ e.val = r • e.val := by
  classical
  obtain ⟨r,x,hx,hl,q,w,hw,hs,hu⟩ := altDomain_sphere_saddle u v M hn hf hj ha
  let S := Finset.univ.filter fun i => 0 < w i
  let T := S.image fun i => (q i).1
  have ht (i) (hi : 0 < w i) : (q i).1 ∈ T :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  refine ⟨r,T,?_,?_,⟨x,hx,(altValue_threshold_iff M (hm x hx) r).mpr hl⟩,?_,?_⟩
  · by_contra h
    have hz : ∀ i, w i = 0 := fun i =>
      le_antisymm (le_of_not_gt fun hi => h ⟨_,ht i hi⟩) (hw i)
    simp [hz] at hs
  · exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  · intro t
    constructor
    · rintro ⟨C,hC,h⟩
      exact (saddle_threshold_iff hw hs hu hx hl t).mp ⟨C,hC,fun i hi =>
        (altSphere_psd_sub_iff (hm C hC _) t).mp (h _ (ht i hi)) (q i).2⟩
    · exact fun h => ⟨x,hx,fun z _ =>
        (altSphere_psd_sub_iff (hm x hx z) t).mpr fun e => h.trans (hl (z,e))⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi' := (Finset.mem_filter.mp hi).2
    refine ⟨(q i).2,fun C hC h => altSphere_active (h _ (ht i hi')) _ ?_⟩
    have hp (k) : 0 ≤ w k * (altValue M (q k) C - r) := by
      rcases (hw k).eq_or_lt with he | he
      · rw [← he,zero_mul]
      exact mul_nonneg he.le (sub_nonneg.mpr
        ((altSphere_psd_sub_iff (hm C hC _) r).mp (h _ (ht k he)) (q k).2))
    have he : ∑ k, w k * (altValue M (q k) C - r) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun k _ => hp k)
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
      exact sub_nonpos.mpr (hu C hC)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp he i (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi'.ne')

end QuantumCommon
