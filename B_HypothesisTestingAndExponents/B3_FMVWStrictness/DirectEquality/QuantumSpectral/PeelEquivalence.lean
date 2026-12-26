import QuantumSpectral.PeelBest
import QuantumSpectral.LinearPeakUnionAffine
import QuantumSpectral.FarThresholdDense

/-! If the retained family is compact and invertible, invertible directions
are enough for the converse. They avoid all extra pure alternatives. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {U : Set (Space m)}

theorem invertible_sources (ht : StateFamily T) (ct : IsCompact T)
    (full : ∀ G ∈ T, IsUnit G) (r : ℝ) :
    (∀ A ∈ flatStates m, IsUnit A → oneWitness {A} T r) ↔
      hull (singleUnion T r) = singleUnion T r := by
  constructor
  · intro all
    rw [hull_singleUnion ht ct r]
    apply Subset.antisymm _ (singleUnion_subset_commonHull ht ct r)
    obtain ⟨d,hd,line⟩ := commonHull_affine_compact ht ct full r
    suffices ∀ Z ∈ commonHull T r, IsUnit Z → Z ∈ singleUnion T r by
      intro X hx
      apply unit_segment_dense hd (singleUnion_compact ht ct r).isClosed
      exact fun t lo hi v => this _ (line X hx t lo hi) v
    intro Z hz v
    by_cases z : Z = 0
    · exact z.symm ▸ zero_mem_singleUnion ht r
    obtain ⟨D,k,a,hD⟩ := ray_decompose z
    have u : IsUnit (Z*Zᴴ) := v.mul (by rw [← Matrix.star_eq_conjTranspose,isUnit_star]; exact v)
    rw [hD] at u
    have ud : IsUnit D := by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      apply isUnit_iff_ne_zero.mpr
      have b := (Matrix.isUnit_iff_isUnit_det _).mp u
      change IsUnit (((Real.exp a:ℂ) • D).det) at b
      rw [Matrix.det_smul] at b
      exact right_ne_zero_of_mul b.ne_zero
    obtain ⟨G,hg,e⟩ := all D k ud
    refine (one_level k hD).mpr ⟨G,hg,?_⟩
    rw [e]
    exact (Positive.gram_rate k (positive_family_of_states ht ct) r a hD).mp hz
  · intro h Z hz _
    exact (all_witness_iff ht ct r).mpr h Z hz

theorem pure_off_units (ht : StateFamily T) (hu : StateFamily U) (sub : U ⊆ T)
    (pure : ∀ B ∈ T \ U, B * B = B) (ha : A ∈ flatStates m) (u : IsUnit A) :
    A ∉ T \ U := by
  intro h
  have e : A = 1 := u.mul_left_cancel (by rw [pure _ h,Matrix.mul_one])
  obtain ⟨G,hg⟩ := hu.1
  have le : G ≤ A := by
    rw [e]
    exact Matrix.le_iff.mpr (state_effect (ht.2 G (sub hg)).1 (hu.2 G hg).2).2
  have g := gram_eq_of_trace le (by rw [ha.2,(hu.2 G hg).2])
  exact h.2 (g ▸ hg)

theorem peel_iff (ht : StateFamily T) (ct : IsCompact T) (hu : StateFamily U)
    (cu : IsCompact U) (sub : U ⊆ T) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B * B = B) (full : ∀ G ∈ U, IsUnit G) (r : ℝ) :
    (∀ S : Set (Space m), StateFamily S → IsCompact S →
      sSup (oneRates S T r) = strongRate S T r) ↔
    (∀ S : Set (Space m), StateFamily S → IsCompact S →
      sSup (oneRates S U r) = strongRate S U r) := by
  rw [joint_single_equality ht ct,joint_single_equality hu cu]
  refine ⟨?_,peel_forward ht ct hu cu sub co pure⟩
  intro h
  apply (invertible_sources hu cu full r).mp
  intro Z hz unit
  exact (peel_witness ht ct hu cu sub co pure hz
    (pure_off_units ht hu sub pure hz unit) r).mp ((all_witness_iff ht ct r).mpr h Z hz)

end QuantumSpectral
