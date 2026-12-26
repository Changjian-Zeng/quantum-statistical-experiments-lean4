import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import QuantumSpectral.MeetHull

noncomputable section
namespace QuantumSpectral
open Filter Topology
open scoped NNReal

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem meet_spectral_small (a : A) {δ ε : ℝ} (hd : δ < 1)
    (h : ∀ φ : A →ₐ[ℂ] ℂ, ‖φ a‖ ≤ δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖a^n‖ < ε := by
  cases subsingleton_or_nontrivial A with
  | inl hs =>
    exact Eventually.of_forall (fun n => by rw [Subsingleton.elim (a^n) 0,norm_zero]; exact he)
  | inr ht =>
    let r : ℝ≥0 := ⟨(max δ 0 + 1) / 2, by positivity⟩
    have rd : δ < (r : ℝ) := by
      change δ < (max δ 0 + 1) / 2
      linarith [le_max_left δ 0]
    have ro : (r : ℝ) < 1 := by
      change (max δ 0 + 1) / 2 < 1
      linarith [max_lt hd zero_lt_one]
    have sp : spectralRadius ℂ a < ENNReal.ofReal (r : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
      apply spectrum.spectralRadius_lt_of_forall_lt
      intro z hz
      obtain ⟨φ,rfl⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
      have hv := (h (WeakDual.CharacterSpace.equivAlgHom φ)).trans_lt rd
      rw [WeakDual.CharacterSpace.equivAlgHom_coe] at hv
      exact hv
    filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
      (gt_mem_nhds sp), eventually_gt_atTop 0,
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.property ro).eventually
        (gt_mem_nhds he)] with n hn en hpow
    have l : ‖a^n‖ ^ (1/(n:ℝ)) < (r : ℝ) := by
      by_contra! hh
      exact not_le.mpr hn (ENNReal.ofReal_le_ofReal hh)
    have u := pow_le_pow_left₀ (by positivity) l.le n
    rw [one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) en.ne'] at u
    exact u.trans_lt hpow

theorem meet_spectral_lift (I : Ideal A) (ci : IsClosed (I : Set A)) (a : A)
    {δ ε : ℝ} (hd : δ < 1)
    (h : ∀ φ : A →ₐ[ℂ] ℂ, (∀ x ∈ I, φ x=0) → ‖φ a‖ ≤ δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ I, ‖a^n-x‖ < ε := by
  have bound (φ : (A ⧸ I) →ₐ[ℂ] ℂ) : ‖φ (Ideal.Quotient.mk I a)‖ ≤ δ := by
    apply h (φ.comp (Ideal.Quotient.mkₐ ℂ I))
    intro x hx
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  filter_upwards [meet_spectral_small _ hd bound (half_pos he)] with n hn
  rw [← map_pow] at hn
  obtain ⟨b,hb,ub⟩ := Ideal.Quotient.norm_mk_lt (Ideal.Quotient.mk I (a^n)) (half_pos he)
  refine ⟨a^n-b,Ideal.Quotient.eq.mp hb.symm,?_⟩
  rw [sub_sub_cancel]
  linarith

end QuantumSpectral

#print axioms QuantumSpectral.meet_spectral_small
#print axioms QuantumSpectral.meet_spectral_lift
