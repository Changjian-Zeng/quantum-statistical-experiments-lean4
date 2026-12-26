import QuantumSpectral.MeetRates

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {S T : Set (Space d)} {X Y : Space d} {δ : ℝ}

theorem dominated_rate (hx : X ∈ flatStates d) (hy : Y ∈ flatStates d)
    (ht : Positive.PositiveFamily T) (e : Real.exp (-δ) • X ≤ Y) (r : ℝ) :
    strongRate {Y} T r ≤ strongRate {X} T r + δ := by
  rw [← sub_le_iff_le_add]
  let a := strongRate {Y} T r
  apply ((Positive.strong_power hx ht r (a-δ)).1).mpr
  have u := ((Positive.strong_power hy ht r a).1).mp le_rfl
  have w : Real.exp (a-δ) • X ≤ Real.exp a • Y := by
    rw [sub_eq_add_neg,Real.exp_add,← smul_smul,Matrix.le_iff,← smul_sub]
    exact (Matrix.le_iff.mp e).smul (Real.exp_pos a).le
  intro n f hf
  obtain ⟨i,k⟩ := u n f hf
  exact ⟨i,(hf.order (hx.1.smul (Real.exp_pos _).le)
    (hy.1.smul (Real.exp_pos _).le) w).trans k⟩

theorem dominated_family (hs : StateFamily S) (cs : IsCompact S)
    (hx : X ∈ S) (ht : StateFamily T) (ct : IsCompact T)
    (e : ∀ Y ∈ S, Real.exp (-δ) • X ≤ Y) (r : ℝ) :
    sSup (familyValues openValues S T r) ≤ sSup (familyValues openValues {X} T r) + δ ∧
    sInf (strictCosts {X} T r) ≤ sInf (strictCosts S T r) := by
  rw [family_value_eq hs ht cs ct,family_value_eq (hs.single hx) ht isCompact_singleton ct,
    (strict_infimum hs ht r).2.2.1,(strict_infimum (hs.single hx) ht r).2.2.1]
  refine ⟨?_,point_rate_le hs ⟨fun G hG => (ht.2 G hG).1,ct⟩ hx r⟩
  obtain ⟨G,hg,k⟩ := (best_witness hs ht cs ct r).1.1
  obtain ⟨Y,hy,v⟩ := Positive.hardest_single hs (pos_of_bare hg) cs r
  change strongRate S {G} r = _ at k
  rw [← k,v]
  exact (dominated_rate (hs.2 X hx) (hs.2 Y hy) (pos_of_bare hg) (e Y hy) r).trans
    (add_le_add_left ((best_witness (hs.single hx) ht isCompact_singleton ct r).1.2
      ⟨G,hg,rfl⟩) _)

end QuantumSpectral
