import QuantumSpectral.StrongNet
import QuantumSpectral.StrongRate

/-! Stability and finite approximation of the exponent on the alternative side. -/
namespace QuantumSpectral
open Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T U : Set (Space m)} {δ ε : ℝ}

theorem rate_transfer (hs : StateFamily S) (ht : StateFamily T) (hu : StateFamily U)
    (hcov : OrderCover T U ε) (r : ℝ) :
    strongRate S T r ≤ strongRate S U (r+ε) :=
  rate_mono hs hu hs ht fun n => best_transfer hs ht hu hcov n r

theorem rate_two_covers (hs : StateFamily S) (ht : StateFamily T) (hu : StateFamily U)
    (htu : OrderCover T U ε) (hut : OrderCover U T δ) (r : ℝ) :
    strongRate S U (r-δ) ≤ strongRate S T r ∧
    strongRate S T r ≤ strongRate S U (r+ε) := by
  refine ⟨?_, rate_transfer hs ht hu htu r⟩
  simpa only [sub_add_cancel] using rate_transfer hs hu ht hut (r-δ)

theorem rate_cover_bound (hs : StateFamily S) (ht : StateFamily T) (hu : StateFamily U)
    (htu : OrderCover T U ε) (he : 0 ≤ ε) (r : ℝ) :
    strongRate S T r ≤ strongRate S U r + ε := by
  refine (rate_transfer hs ht hu htu r).trans ?_
  simpa only [add_sub_cancel_left] using (rate_shift hs hu (le_add_of_nonneg_right he : r ≤ r+ε)).2

theorem rate_cover_dist (hs : StateFamily S) (ht : StateFamily T) (hu : StateFamily U)
    (htu : OrderCover T U ε) (hut : OrderCover U T ε) (he : 0 ≤ ε) (r : ℝ) :
    |strongRate S T r - strongRate S U r| ≤ ε := by
  have up := rate_cover_bound hs ht hu htu he r
  have lo := rate_cover_bound hs hu ht hut he r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rate_subfamily (hs : StateFamily S) (ht : StateFamily T) (sub : U ⊆ T)
    (hne : U.Nonempty) (r : ℝ) : strongRate S U r ≤ strongRate S T r :=
  rate_mono hs ht hs (ht.of_subset sub hne) fun n =>
    best_restrict hs ht hs (Subset.refl S) sub n le_rfl

theorem rate_internal_net (ht : StateFamily T) (hc : IsCompact T)
    (hpd : ∀ Y ∈ T, Y.PosDef) (he : 0 < ε) :
    ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧ F.Nonempty ∧
      ∀ S, StateFamily S → ∀ r : ℝ,
        strongRate S F r ≤ strongRate S T r ∧
        strongRate S T r ≤ strongRate S F (r+ε) ∧
        strongRate S T r ≤ strongRate S F r + ε := by
  obtain ⟨F,sub,fin,ne,cov⟩ := compact_order_cover ht hc hpd he
  have hf := ht.of_subset sub ne
  exact ⟨F,sub,fin,ne,fun S hs r => ⟨rate_subfamily hs ht sub ne r,
    rate_transfer hs ht hf cov r, rate_cover_bound hs ht hf cov he.le r⟩⟩

theorem rate_sup_of_covers (hs : StateFamily S) (ht : StateFamily T)
    (h : ∀ ε : ℝ, 0 < ε → ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧
      F.Nonempty ∧ OrderCover T F ε) (r : ℝ) :
    strongRate S T r = sSup {a | ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧
      F.Nonempty ∧ strongRate S F r = a} := by
  let A := {a | ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧ F.Nonempty ∧ strongRate S F r = a}
  have upper : ∀ a ∈ A, a ≤ strongRate S T r := by
    rintro _ ⟨F,sub,_,ne,rfl⟩
    exact rate_subfamily hs ht sub ne r
  apply le_antisymm
  · change strongRate S T r ≤ sSup A
    by_contra! bad
    let ε := (strongRate S T r - sSup A) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr bad)
    obtain ⟨F,sub,fin,ne,cov⟩ := h ε he
    have mem : strongRate S F r ∈ A := ⟨F,sub,fin,ne,rfl⟩
    have le := le_csSup (show BddAbove A from ⟨_,upper⟩) mem
    have bound := rate_cover_bound hs ht (ht.of_subset sub ne) cov he.le r
    unfold ε at bound
    linarith
  · obtain ⟨Y,hY⟩ := ht.1
    exact csSup_le (show A.Nonempty from
      ⟨_,{Y},singleton_subset_iff.mpr hY,finite_singleton Y,singleton_nonempty Y,rfl⟩) upper

theorem rate_finite_sup (hs : StateFamily S) (ht : StateFamily T) (hc : IsCompact T)
    (hpd : ∀ Y ∈ T, Y.PosDef) (r : ℝ) :
    strongRate S T r = sSup {a | ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧
      F.Nonempty ∧ strongRate S F r = a} :=
  rate_sup_of_covers hs ht (fun _ => compact_order_cover ht hc hpd) r

end QuantumSpectral
