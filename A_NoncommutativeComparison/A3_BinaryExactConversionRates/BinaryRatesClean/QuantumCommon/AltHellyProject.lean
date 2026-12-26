import QuantumCommon.AltHellySphere
import QuantumCommon.AltHellyActive

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I G Z E : Type} [Fintype I] [DecidableEq I]

theorem altSphere_psd_sub_iff {A : Sq I} (ha : A.IsHermitian) (t : ℝ) :
    (A - t • (1 : Sq I)).PosSemidef ↔
    ∀ x : AltSphere I, t ≤ (star x.val ⬝ᵥ (A *ᵥ x.val)).re := by
  rw [altSphere_psd_iff (ha.sub
    ((isHermitian_one : (1 : Sq I).IsHermitian).smul (by simp [IsSelfAdjoint])))]
  apply forall_congr'
  intro x
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    x.property, Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, sub_nonneg]

theorem altValue_threshold_iff (M : Z → E → Sq I) {C : E} (hm : ∀ z, (M z C).IsHermitian)
    (t : ℝ) :
    (∀ z, (M z C - t • (1 : Sq I)).PosSemidef) ↔ ∀ j, t ≤ altValue M j C := by
  exact ⟨fun h j => (altSphere_psd_sub_iff (hm j.1) t).mp (h j.1) j.2,
    fun h z => (altSphere_psd_sub_iff (hm z) t).mpr (fun x => h (z,x))⟩

/-- A bounded subfamily of parameters preserves all feasible uniform
    matrix shifts. This assertion concerns existence of a feasible point. -/
theorem altDomain_finite_shifts [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (u : WinFace X) (v : WinFace Y)
    [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (M : Z → Sq (u.W × v.W) → Sq u.W) (hn : (altDomain u v).Nonempty)
    (hf : ∀ z, Continuous (M z)) (hj : ∀ C, Continuous fun z => M z C)
    (ha : ∀ z C D (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      M z (a • C + b • D) = a • M z C + b • M z D)
    (hm : ∀ C ∈ altDomain u v, ∀ z, (M z C).IsHermitian) :
    ∃ T : Finset Z, T.Nonempty ∧ T.card ≤ altDim u.W v.W ∧
      ∀ t : ℝ, (∃ C ∈ altDomain u v, ∀ z, (M z C - t • (1 : Sq u.W)).PosSemidef) ↔
        ∃ C ∈ altDomain u v, ∀ z ∈ T, (M z C - t • (1 : Sq u.W)).PosSemidef := by
  obtain ⟨r,x,hx,hl,q,w,hw,hs,hu⟩ := altDomain_sphere_saddle u v M hn hf hj ha
  obtain ⟨T,ht,hc,_,h⟩ := saddle_projection Prod.fst hw hs hu hx hl
  refine ⟨T,ht,hc,fun t => ?_⟩
  constructor
  · rintro ⟨C,hC,h'⟩
    exact ⟨C,hC,fun z _ => h' z⟩
  · rintro ⟨C,hC,h'⟩
    have he := (h t).mp ⟨C,hC,fun j hj' =>
      (altSphere_psd_sub_iff (hm C hC j.1) t).mp (h' j.1 hj') j.2⟩
    exact ⟨x,hx,(altValue_threshold_iff M (hm x hx) t).mpr fun j => he.trans (hl j)⟩

end QuantumCommon
