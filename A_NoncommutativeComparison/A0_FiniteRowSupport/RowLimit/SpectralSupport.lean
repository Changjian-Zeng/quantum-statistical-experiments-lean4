import SpectralGauge

noncomputable section
namespace ListSpectrum
set_option maxHeartbeats 1000000

variable {M : Type*} [AddCommMonoid M] [Preorder M]

def tangentAt (y : M) (c : ℝ) : Set (M → ℝ) :=
  {p | Gauge p ∧ ∀ x, p (x+y) = p x + c}

theorem tangent_chain (y : M) (c : ℝ) (S : Set (M → ℝ)) (hs : S ⊆ tangentAt y c)
    (chain : IsChain (· ≥ ·) S) (f : M → ℝ) (hf : f ∈ S) :
    ∃ g ∈ tangentAt y c, ∀ z ∈ S, g ≤ z := by
  let _ : Nonempty S := ⟨f,hf⟩
  let g : M → ℝ := fun x => ⨅ p : S, p.val x
  have lo (p : S) (x) : g x ≤ p.val x :=
    ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact (hs i.property).1.pos x⟩ p
  have hi (x) : 0 ≤ g x := le_ciInf fun i => (hs i.property).1.pos x
  refine ⟨g,⟨⟨hi,?_,?_,?_⟩,?_⟩,fun z hz => lo ⟨z,hz⟩⟩
  · intro x z h
    exact le_ciInf fun i => (lo i x).trans ((hs i.property).1.mono h)
  · intro x z
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun p => ?_
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    refine le_ciInf fun q => ?_
    rw [sub_le_iff_le_add']
    rcases chain.total p.property q.property with h|h
    · exact (lo q _).trans (((hs q.property).1.sub _ _).trans (add_le_add (h x) le_rfl))
    exact (lo p _).trans (((hs p.property).1.sub _ _).trans (add_le_add le_rfl (h z)))
  · intro n x
    rcases n with _|n
    · rw [zero_smul,Nat.cast_zero,zero_mul]
      exact le_antisymm ((lo ⟨f,hf⟩ 0).trans_eq (hs hf).1.at_zero) (hi _)
    have h : (0:ℝ) < (n+1:ℕ) := by positivity
    apply le_antisymm
    · rw [mul_comm,← div_le_iff₀ h]
      refine le_ciInf fun i => ?_
      rw [div_le_iff₀ h,mul_comm,← (hs i.property).1.scale]
      exact lo _ _
    refine le_ciInf fun i => ?_
    rw [(hs i.property).1.scale]
    exact mul_le_mul_of_nonneg_left (lo _ _) h.le
  intro x
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun i => ?_
    rw [sub_le_iff_le_add,← (hs i.property).2]
    exact lo _ _
  refine le_ciInf fun i => ?_
  rw [(hs i.property).2]
  exact add_le_add_left (lo _ _) _

theorem support [AddLeftMono M] (h0 : ∀ x : M, 0 ≤ x) {p : M → ℝ} (hp : Gauge p) (y : M) :
    ∃ g : M → ℝ, Gauge g ∧ g ≤ p ∧ g y = p y ∧ ∀ x z, g (x+z) = g x + g z := by
  obtain ⟨g,small,⟨hg,touch⟩,minimal⟩ := zorn_ge_nonempty₀ (tangentAt y (p y))
    (tangent_chain y (p y)) (translate p y) ⟨hp.translated h0 y,hp.translated_touch h0 y⟩
  refine ⟨g,hg,small.trans (hp.translated_small h0 y),?_,?_⟩
  · simpa [hg.at_zero] using touch 0
  intro x z
  have eq : g = translate g z :=
    le_antisymm (minimal (y := translate g z)
      ⟨hg.translated h0 z,hg.preserve h0 touch z⟩ (hg.translated_small h0 z))
      (hg.translated_small h0 z)
  simpa only [← eq] using hg.translated_touch h0 z x

end ListSpectrum

#print axioms ListSpectrum.tangentAt
#print axioms ListSpectrum.tangent_chain
#print axioms ListSpectrum.support
