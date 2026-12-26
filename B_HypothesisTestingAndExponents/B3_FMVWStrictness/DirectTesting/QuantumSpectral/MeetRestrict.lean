import QuantumSpectral.MeetRestrictAlgebra

noncomputable section
namespace QuantumSpectral
open Set Matrix Filter
open scoped Matrix.Norms.Frobenius

/-- Large powers of a polynomial strictly bounded on the fixed section of the
polynomial hull have arbitrarily small polynomial extensions to the original
compact set. The extension agrees identically on the entire fixed plane. -/
theorem meet_restrict {d : ℕ} {E : Set (Space d)} {R : Space d} {p : Space d → ℂ}
    {δ ε : ℝ} (ce : IsCompact E) (hp : Poly p) (hd : δ < 1)
    (h : ∀ Y ∈ hull E, R * Y = Y → ‖p Y‖ ≤ δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ q : Space d → ℂ, Poly q ∧
      (∀ Y, R * Y = Y → q Y = p Y ^ n) ∧ (∀ Y ∈ E, ‖q Y‖ ≤ ε) := by
  have pp (n : ℕ) : Poly (fun Y => p Y ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using (Poly.const (m := d) 1)
    | succ n ih => simpa only [pow_succ] using ih.mul hp
  rcases E.eq_empty_or_nonempty with en|en
  · exact Eventually.of_forall (fun n => ⟨_,pp n,fun _ _ => rfl,by simp [en]⟩)
  have : CompactSpace ↥E := isCompact_iff_compactSpace.mp ce
  have : Nonempty ↥E := en.to_subtype
  have bound (φ : MeetAlg E →ₐ[ℂ] ℂ) (hv : ∀ f ∈ meetIdeal E R, φ f = 0) :
      ‖φ (meetPolyMap E hp)‖ ≤ δ := by
    rw [meetCharacter_poly]
    exact h _ (meetCharacter_hull φ) (meetCharacter_fixed R φ hv)
  filter_upwards [meet_spectral_lift (meetIdeal E R) (meetIdeal_closed E R)
    (meetPolyMap E hp) hd bound (half_pos he)] with n hn
  obtain ⟨x,hx,sm⟩ := hn
  change x.val ∈ closure (meetVanish E R) at hx
  obtain ⟨g,⟨q,hq,zq,eq⟩,ug⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  have l : ‖((meetPolyMap E hp)^n).val - g‖ ≤ ε := by
    have a := dist_triangle ((meetPolyMap E hp)^n).val x.val g
    rw [dist_eq_norm_sub,dist_eq_norm_sub] at a
    change ‖((meetPolyMap E hp)^n).val - x.val‖ < ε/2 at sm
    linarith
  refine ⟨_,(pp n).sub hq,fun Y hY => by simp [zq Y hY],?_⟩
  intro Y hY
  have k := ((ContinuousMap.norm_le _ he.le).mp l) ⟨Y,hY⟩
  change ‖((meetPolyMap E hp).val ^ n) ⟨Y,hY⟩ - g ⟨Y,hY⟩‖ ≤ ε at k
  rw [ContinuousMap.pow_apply,eq] at k
  exact k

end QuantumSpectral

#print axioms QuantumSpectral.meet_restrict
