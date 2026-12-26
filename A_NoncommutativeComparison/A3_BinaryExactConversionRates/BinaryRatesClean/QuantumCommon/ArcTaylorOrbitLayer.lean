import QuantumCommon.ArcTaylorOrbitHull

/-! Invariant layers obtained by enlarging high spectral subspaces. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Sq I} {S : StarSubalgebra ℂ (Sq I)} {t : ℝ}

/-- Orthogonality expressed with the usual Hermitian form on coordinate vectors. -/
def arcOrbitPerp (P : Submodule ℂ (I → ℂ)) : Submodule ℂ (I → ℂ) where
  carrier := {v | ∀ u ∈ P, star u ⬝ᵥ v = 0}
  zero_mem' := by intro u _; exact dotProduct_zero _
  add_mem' := by
    intro a b ha hb u hu
    rw [dotProduct_add,ha u hu,hb u hu,add_zero]
  smul_mem' := by
    intro c a ha u hu
    rw [dotProduct_smul,ha u hu,smul_zero]

def arcOrbitSpec (hd : D.PosSemidef) (s : Set ℝ) : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : {i // hd.1.eigenvalues i ∈ s} =>
    (hd.1.eigenvectorUnitary : Sq I).col i.val))

def arcOrbitHigh (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef) (s : Set ℝ) :
    Submodule ℂ (I → ℂ) := arcOrbitHull S (arcOrbitSpec hd s)

def arcOrbitLayer (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef) (t : ℝ) :
    Submodule ℂ (I → ℂ) :=
  arcOrbitHigh S hd (Set.Ici t) ⊓ arcOrbitPerp (arcOrbitHigh S hd (Set.Ioi t))

theorem arcOrbitHigh_mono (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef)
    {s u : Set ℝ} (h : s ⊆ u) : arcOrbitHigh S hd s ≤ arcOrbitHigh S hd u := by
  apply arcOrbitHull_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,h i.property⟩,rfl⟩

theorem arcOrbitHigh_col (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef)
    {s : Set ℝ} {i : I} (hi : hd.1.eigenvalues i ∈ s) :
    (hd.1.eigenvectorUnitary : Sq I).col i ∈ arcOrbitHigh S hd s :=
  arcOrbitHull_le S _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem arcOrbitLayer_mem {hd : D.PosSemidef} {M : Sq I} (hm : M ∈ S)
    {v : I → ℂ} (hv : v ∈ arcOrbitLayer S hd t) : M *ᵥ v ∈ arcOrbitLayer S hd t := by
  refine ⟨arcOrbitHull_mem hm hv.1,?_⟩
  intro u hu
  have h := hv.2 (Mᴴ *ᵥ u) (arcOrbitHull_mem (S.star_mem' hm) hu)
  rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec] at h
  exact h

theorem arcOrbitLayer_orthogonal {hd : D.PosSemidef} {s : ℝ} (h : t < s)
    {u v : I → ℂ} (hu : u ∈ arcOrbitLayer S hd s) (hv : v ∈ arcOrbitLayer S hd t) :
    star u ⬝ᵥ v = 0 :=
  hv.2 u (arcOrbitHigh_mono S hd (Set.Ici_subset_Ioi.mpr h) hu.1)

theorem arcOrbitSpec_trace (hd : D.PosSemidef) (ht : 0 ≤ t) :
    t * finrank ℂ (arcOrbitSpec hd (Set.Ici t)) ≤ D.trace.re := by
  classical
  let d := hd.1.eigenvalues
  let p := fun i => d i ∈ Set.Ici t
  have hf : finrank ℂ (arcOrbitSpec hd (Set.Ici t)) ≤ Fintype.card {i // p i} :=
    finrank_range_le_card (R := ℂ) (fun i : {i // p i} => (hd.1.eigenvectorUnitary : Sq I).col i.val)
  rw [hd.1.trace_eq_sum_eigenvalues,Complex.re_sum]
  change _ ≤ ∑ i, d i
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) ht).trans ?_
  rw [← Fintype.sum_subtype_add_sum_subtype p d]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ => hd.eigenvalues_nonneg i.val)
  calc
    _ = ∑ _i : {i // p i}, t := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => i.property

theorem arcOrbitLayer_trace (S : StarSubalgebra ℂ (Sq I)) (hd : D.PosSemidef)
    (ht : 0 ≤ t) : t * finrank ℂ (arcOrbitLayer S hd t) ≤ finrank ℂ S * D.trace.re := by
  have hr : finrank ℂ (arcOrbitLayer S hd t) ≤
      finrank ℂ S * finrank ℂ (arcOrbitSpec hd (Set.Ici t)) :=
    (Submodule.finrank_mono (show arcOrbitLayer S hd t ≤ arcOrbitHigh S hd (Set.Ici t) from
      inf_le_left)).trans (arcOrbitHull_finrank _ _)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) ht).trans ?_
  rw [Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (arcOrbitSpec_trace hd ht) (Nat.cast_nonneg _)

end QuantumCommon
