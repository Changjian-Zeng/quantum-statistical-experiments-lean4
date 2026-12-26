import QuantumSpectral.StrongFrame

namespace QuantumSpectral

open Module Set

/-- With a compact enclosure, an arbitrarily small relaxation of the
coefficient bound allows every selected vector to stay in the original family. -/
theorem approximate_frame {K E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (z : K → E) {L : Set E} (hL : IsCompact L) (hz : Set.range z ⊆ L)
    (hs : Submodule.span ℂ (Set.range z) = ⊤) {C : ℝ} (hC : 1 < C) :
    ∃ p : Fin (Module.finrank ℂ E) → K, ∀ x : K,
      ∃ c : Fin (Module.finrank ℂ E) → ℂ, (∀ i, ‖c i‖ ≤ C) ∧
        z x = ∑ i, c i • z (p i) := by
  classical
  obtain ⟨ι, a, _, hsp, hli⟩ := exists_linearIndependent' ℂ z
  let b := Basis.mk hli (hsp.trans hs).ge
  let _ : Finite ι := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℂ E)
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Module.finrank ℂ E
  let e : ι ≃ Fin d := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let B := b.reindex e
  let q := a ∘ e.symm
  have hq : z ∘ q = ⇑B := by
    funext i
    simp [B, b, q]
  let D (p : Fin d → K) := ‖B.det (z ∘ p)‖
  have hbd : BddAbove (range D) := by
    have hm : Continuous (fun v : Fin d → E => B.toMatrix v) := by
      apply continuous_matrix
      intro i j
      exact (B.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    have hc : IsCompact (Set.pi univ (fun _ : Fin d => L)) := isCompact_univ_pi fun _ => hL
    apply (hc.image hm.matrix_det.norm).bddAbove.mono
    rintro _ ⟨v, rfl⟩
    exact ⟨z ∘ v, fun i _ => hz ⟨v i, rfl⟩, rfl⟩
  let M := sSup (range D)
  have hM : 0 < M := by
    have h : 0 < D q := by simp [D, hq, Basis.det_self]
    exact h.trans_le (le_csSup hbd ⟨q, rfl⟩)
  have hC0 := zero_lt_one.trans hC
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_lt_csSup (show (range D).Nonempty from ⟨_, q, rfl⟩)
    (div_lt_self hM hC)
  have hpos : 0 < ‖B.det (z ∘ p)‖ := (div_pos hM hC0).trans hp
  obtain ⟨hi, ht⟩ := B.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hpos))
  let F := Basis.mk hi ht.ge
  refine ⟨p, fun x => ⟨fun i => F.coord i (z x), fun i => ?_, ?_⟩⟩
  · have hu := congrArg (fun f : E →ₗ[ℂ] ℂ => f (z x))
      (B.det_smul_mk_coord_eq_det_update hi ht.ge i)
    change B.det (z ∘ p) * F.coord i (z x) = B.det (Function.update (z ∘ p) i (z x)) at hu
    rw [← Function.comp_update] at hu
    apply le_of_mul_le_mul_left _ hpos
    rw [← norm_mul, hu]
    exact (le_csSup hbd ⟨Function.update p i x, rfl⟩).trans ((div_lt_iff₀ hC0).mp hp).le
  · simpa only [F, Basis.coord_apply, Basis.coe_mk, Function.comp_apply] using
      (F.sum_repr (z x)).symm

end QuantumSpectral
