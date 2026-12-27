import LpiNode

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
variable {P : Finset T → Sq D} {g : Finset T → ℕ → MvPolynomial (D × D) ℂ}
  {d l b K : ℕ} {A M : ℝ} {t : Finset T}

theorem node_fill (hp : Grid P) (hb : GridBounds P K A) (hM : 1 ≤ M)
    (ho : DataTo P g d (K*l) (b*l) (M^l)) (ht : t.card ≤ d+1)
    (hl : 1 ≤ l) :
    ∃ f : ℕ → Pol, Jet (P t-P ∅) ((b+1)*l) ((A^(3*b+5)*M)^l) f ∧
      ∀ s ∈ lowerNodes t, MatchJet (P s) (P t) l (g s) f := by
  have hw : 1 ≤ (A^(3*b+5)*M)^l := one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.2.1) hM)
  have ex (n : ℕ) : ∃ q : Pol,
      (n = 0 → q = 1) ∧ q.IsHomogeneous n ∧ Sand (P t-P ∅) (P t-P ∅) q = q ∧
      ((b+1)*l < n → q = 0) ∧ Mass (Scale 1) q ≤ (A^(3*b+5)*M)^l ∧
      ∀ s ∈ lowerNodes t, q - SeriesMove (Letter (P s-P t)) (g s) n ∈ (DefectIdeal (P s))^l := by
    by_cases h : n = 0
    · subst n
      refine ⟨1,fun _ => rfl,isHomogeneous_one _ _,map_one _,by omega,?_,?_⟩
      · rwa [mass_one]
      intro s hs
      rw [move_initial,(old_jet ho ht s hs).1,sub_self]
      exact Ideal.zero_mem _
    by_cases hn : n ≤ (b+1)*l
    · obtain ⟨q,hh,hf,hg,hs⟩ := node_glue hp hb hM ho ht hl n hn
      exact ⟨q,fun e => (h e).elim,hh,hf,fun e => (not_lt.mpr hn e).elim,hg,hs⟩
    refine ⟨0,fun e => (h e).elim,isHomogeneous_zero _ _ _,map_zero _,fun _ => rfl,?_,?_⟩
    · simpa using (zero_le_one.trans hw : (0:ℝ) ≤ _)
    intro s hs
    rw [zero_sub]
    have hx : Letter (P s-P t) ∈ DefectIdeal (P s) :=
      letter_mem _ _ (by rw [Matrix.sub_mul,hp.1,(hp.2.1 s t (lower_spec.mp hs).1).1,sub_self])
    apply Submodule.neg_mem
    refine move_tail _ _ hx _ (b*l) _ _ (old_jet ho ht s hs).2.2.2.1 ?_
    rw [Nat.add_mul,one_mul] at hn
    omega
  choose f h0 hh hq hz hm hi using ex
  exact ⟨f,⟨h0 0 rfl,hh,hq,hz,hm⟩,fun s hs n => hi n s hs⟩


end LocalPolynomialInterpolation
