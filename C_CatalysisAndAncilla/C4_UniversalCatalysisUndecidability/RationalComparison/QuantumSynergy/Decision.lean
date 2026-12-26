import QuantumSynergy.Effective

namespace QuantumSynergy
open MultiHypCatalysis

variable {s d : ℕ}

/-- Membership is asked on lists of signed generators before quotienting. -/
def DecidesMembership (g : Fin s → WordPair) : Prop :=
  ∃ f : Input → Bool, Computable f ∧ ∀ x, f x = true ↔ asWord x ∈ f2ProdSubgroup g

def Promised (L : Experiment 6 d) : Prop :=
  IsPairwiseNonOrthogonal L ∧ CommonEquality L ∧ (Future Eq L ∨ RationalGap L)

/-- A partial recursive program is required to halt and answer correctly
only on the promised tables. The input coding need not be unique. -/
def Solves (d : ℕ) (query : Experiment 6 d → Prop) : Prop :=
  ∃ p : CodeTable d →. Bool, Partrec p ∧
    ∀ T, Promised (experimentOfCode T) →
      ∃ b, b ∈ p T ∧ (b = true ↔ query (experimentOfCode T))

def SeparatingQuery (query : Experiment 6 d → Prop) : Prop :=
  ∀ L, (Future Eq L → query L) ∧ (RationalGap L → ¬ query L)

theorem membership_of_solver (hs : 1 ≤ s) (g : Fin s → WordPair)
    {query : Experiment 6 (Ambient s) → Prop} (sep : SeparatingQuery query)
    (solves : Solves (Ambient s) query) : DecidesMembership g := by
  obtain ⟨F,hF,rep⟩ := effective_tables hs g
  obtain ⟨p,hp,spec⟩ := solves
  have valid (x : Input) : Promised (experimentOfCode (F x)) := by
    have h := rep x
    refine ⟨h.2.1,(inert_transfer hs g _ _ h).1,?_⟩
    obtain ⟨a,_,_,_,e⟩ := rational_reduction hs g _ _ h 0
    by_cases m : asWord x ∈ f2ProdSubgroup g
    · exact Or.inr (e.mpr m)
    · exact Or.inl (a.mpr m)
  choose b hit correct using fun x => spec (F x) (valid x)
  have hb : Computable b := (hp.comp hF).of_eq_tot hit
  refine ⟨fun x => !(b x), Primrec.not.to_comp.comp hb, fun x => ?_⟩
  obtain ⟨a,_,_,_,e⟩ := rational_reduction hs g _ _ (rep x) 0
  obtain ⟨yes,no⟩ := sep (experimentOfCode (F x))
  have eq : b x = true ↔ asWord x ∉ f2ProdSubgroup g := by
    rw [correct x]
    exact ⟨fun good hm => no (e.mpr hm) good,fun bad => yes (a.mpr bad)⟩
  simpa using not_congr eq

theorem test_sep (d q : ℕ) : SeparatingQuery (d := d) (RationalTest Eq · q) ∧
    SeparatingQuery (d := d) (RationalTest (· ≥ ·) · q) := by
  constructor
  · intro L
    refine ⟨fun e => restrict_to_tables _ L q e,fun gap he => gap_refutes gap q ?_⟩
    intro j J hj
    exact (he J hj).ge
  · intro L
    refine ⟨fun e => ?_,fun gap => gap_refutes gap q⟩
    intro j J hj
    exact (restrict_to_tables _ L q e J hj).ge

theorem future_sep (d : ℕ) : SeparatingQuery (d := d) (Future Eq) ∧
    SeparatingQuery (d := d) (Future (· ≥ ·)) := by
  obtain ⟨eq,ge⟩ := test_sep d 0
  constructor
  · intro L
    exact ⟨fun e => e,fun gap h => (eq L).2 gap (restrict_to_tables _ L 0 h)⟩
  · intro L
    refine ⟨fun e => ?_,fun gap h => (ge L).2 gap (restrict_to_tables _ L 0 h)⟩
    intro j J hj v a b hb X hx he inj Y hy
    exact (e J hj v hb X hx he inj Y hy).ge

theorem conditional_hardness (hs : 1 ≤ s) (g : Fin s → WordPair)
    (hard : ¬ DecidesMembership g) :
    (¬ Solves (Ambient s) (Future Eq)) ∧
    (¬ Solves (Ambient s) (Future (· ≥ ·))) ∧
    ∀ q : ℕ, (¬ Solves (Ambient s) (RationalTest Eq · q)) ∧
      (¬ Solves (Ambient s) (RationalTest (· ≥ ·) · q)) := by
  have no {Q : Experiment 6 (Ambient s) → Prop} (sep : SeparatingQuery Q) :
      ¬ Solves (Ambient s) Q := fun h => hard (membership_of_solver hs g sep h)
  exact ⟨no (future_sep _).1,no (future_sep _).2,
    fun q => ⟨no (test_sep _ q).1,no (test_sep _ q).2⟩⟩

end QuantumSynergy
