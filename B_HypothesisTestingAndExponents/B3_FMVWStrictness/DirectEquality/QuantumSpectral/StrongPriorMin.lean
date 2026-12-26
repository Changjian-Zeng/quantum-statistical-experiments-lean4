import QuantumSpectral.StrongHull
import QuantumSpectral.StrongEquatorGrid

/-! A lower bound for the size of an augmented prior at the equatorial endpoint. -/
namespace QuantumSpectral
open Set
open scoped MatrixOrder ComplexOrder

/-- The prior may use arbitrary normalized states in addition to scaled equatorial states.
Even dominance at the single length n already needs at least n+1 labels. -/
theorem equator_prior_min {r : ℝ} (hr : Real.log 2 < r) {n k : ℕ}
    (P : Fin k → Space 2) (hp : ∀ i, P i ∈ augmentedTests equator r)
    {w : Fin k → ℝ} (hw : Prior w)
    (hd : MixedDom P (Real.exp (r - Real.log 2) • phaseState 0) n w) :
    n+1 ≤ k := by
  have hk : 0 < k := by
    by_contra! h
    have z := Nat.eq_zero_of_le_zero h
    subst k
    have bad := hw.2
    simp at bad
  obtain ⟨Y,hY⟩ := equator_family.1
  have cover (i : Fin k) : ∃ Z ∈ equator,
      P i ∈ flatStates 2 ∨ P i = Real.exp r • Z := by
    rcases hp i with h|⟨Z,hZ,e⟩
    · exact ⟨Y,hY,Or.inl h⟩
    · exact ⟨Z,hZ,Or.inr e.symm⟩
  choose Q hQ hcase using cover
  let F := range Q
  have sub : F ⊆ equator := by
    rintro _ ⟨i,rfl⟩
    exact hQ i
  have ne : F.Nonempty := ⟨_,⟨⟨0,hk⟩,rfl⟩⟩
  have fin : F.Finite := finite_range _
  have card : F.ncard ≤ k := by
    unfold F
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  refine (equator_grid_min (n := n) sub fin ne hr ?_).trans card
  refine le_antisymm ?_ (best_restrict phase_center_family equator_family phase_center_family
    (Subset.refl _) sub n le_rfl)
  have hF : StateFamily F := ⟨ne,fun Z hZ => equator_family.2 Z (sub hZ)⟩
  obtain ⟨f,hf,lo,hi⟩ := best_realized phase_center_family hF n r
  have bound (i : Fin k) : f (P i) ≤ 1 := by
    rcases hcase i with h|e
    · exact (hf.bounds h.1 h.2).2
    · rw [e,hf.trial.exp_scale (equator_family.2 _ (hQ i)).1]
      exact (exp_equiv n r _).mpr (hi _ ⟨i,rfl⟩)
  have pos (i : Fin k) : (P i).PosSemidef := augmented_pos equator_family r ⟨P i,hp i⟩
  have b := (mixed_iff_trials pos ((phase_positive 0).smul
    (Real.exp_pos (r - Real.log 2)).le) hw.1).mp hd f hf.trial
  rw [hf.trial.exp_scale (phase_positive 0)] at b
  rw [equator_best, max_eq_right (sub_nonneg.mpr hr.le)]
  refine (lo _ (mem_singleton _)).trans ((exp_equiv n _ _).mp (b.trans ?_))
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hw.1 i) (bound i)).trans_eq hw.2

end QuantumSpectral
