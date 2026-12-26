import QuantumSpectral.Reading

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {E F : Set (Space m)} {X : Space m}

/-- Discard any part annihilated by a polynomial nonzero at the point.
Only the retained set needs compactness. -/
theorem hull_cut (ce : IsCompact E) (hx : X ∈ hull F) {p : Space m → ℂ}
    (hp : Poly p) (hn : p X ≠ 0) (hz : ∀ Y ∈ F, Y ∈ E ∨ p Y = 0) :
    X ∈ hull E := by
  have pc := norm_pos_iff.mpr hn
  have ne : E.Nonempty := by
    by_contra h
    apply pc.not_ge
    apply hx p hp
    intro Y hy
    rw [(hz Y hy).resolve_left (fun he => h ⟨Y,he⟩),norm_zero]
  obtain ⟨U,hu,top⟩ := ce.exists_isMaxOn ne hp.cont.norm.continuousOn
  intro f pf b hb
  by_contra! gt
  have pos := lt_of_le_of_lt (norm_nonneg _) ((hb U hu).trans_lt gt)
  have bp := (norm_nonneg _).trans (hb U hu)
  let q (Z : Space m) := f Z * (f X)⁻¹
  have pq : Poly q := pf.mul (Poly.const _)
  have ppn (n : ℕ) : Poly (fun Z => q Z ^ n) := by
    induction n with
    | zero => simpa using (Poly.const (m := m) 1)
    | succ k ih => simpa only [pow_succ] using ih.mul pq
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp pos.le)
    ((div_lt_one pos).mpr gt)).const_mul ‖p U‖
  rw [mul_zero] at lim
  obtain ⟨n,nlt⟩ := (lim.eventually (gt_mem_nhds pc)).exists
  apply nlt.not_ge
  have qx : q X = 1 := mul_inv_cancel₀ (norm_pos_iff.mp pos)
  have h := hx _ (hp.mul (ppn n)) (‖p U‖ * (b / ‖f X‖) ^ n) (by
    intro Z hZ
    rcases hz Z hZ with hE | he
    · rw [norm_mul,norm_pow]
      have l : ‖q Z‖ ≤ b / ‖f X‖ := by
        unfold q
        rw [norm_mul,norm_inv,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hb Z hE) pos.le
      exact mul_le_mul (top hE) (pow_le_pow_left₀ (norm_nonneg _) l _) (by positivity)
        (norm_nonneg _)
    · rw [he,zero_mul,norm_zero]
      positivity)
  simpa only [qx,one_pow,mul_one] using h

/-- One product works simultaneously for a finite collection of discarded labels. -/
theorem finite_cut {ι : Type} {I : Set ι} (fi : I.Finite) (R : ι → Space m → Prop)
    (h : ∀ B ∈ I, ∃ p, Poly p ∧ p X ≠ 0 ∧ ∀ Y, R B Y → p Y = 0) :
    ∃ p, Poly p ∧ p X ≠ 0 ∧ ∀ B ∈ I, ∀ Y, R B Y → p Y = 0 := by
  induction I, fi using Set.Finite.induction_on with
  | empty => exact ⟨_,Poly.const 1,one_ne_zero,by simp⟩
  | @insert B S _ _ ih =>
    obtain ⟨p,hp,np,zp⟩ := h B (Or.inl rfl)
    obtain ⟨q,hq,nq,zq⟩ := ih (fun D hD => h D (Or.inr hD))
    refine ⟨_,hp.mul hq,mul_ne_zero np nq,?_⟩
    rintro D (rfl|hD) Y hY
    · rw [zp Y hY,zero_mul]
    · rw [zq D hD Y hY,mul_zero]

end QuantumSpectral

#print axioms QuantumSpectral.hull_cut
#print axioms QuantumSpectral.finite_cut
