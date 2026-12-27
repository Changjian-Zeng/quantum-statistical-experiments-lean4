import LpiStage

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
variable {P : Finset T → Sq D} {g : Finset T → ℕ → MvPolynomial (D × D) ℂ}
  {d l b K : ℕ} {A M : ℝ} {t : Finset T}

theorem node_glue (hp : Grid P) (hb : GridBounds P K A) (hM : 1 ≤ M)
    (ho : DataTo P g d (K*l) (b*l) (M^l)) (ht : t.card ≤ d+1)
    (hl : 1 ≤ l) (n : ℕ) (hn : n ≤ (b+1)*l) :
    ∃ q : Pol, q.IsHomogeneous n ∧ Sand (P t-P ∅) (P t-P ∅) q = q ∧
      Mass (Scale 1) q ≤ (A^(3*b+5)*M)^l ∧
      ∀ s ∈ lowerNodes t, q - SeriesMove (Letter (P s-P t)) (g s) n ∈ (DefectIdeal (P s))^l := by
  let p (s : Finset T) := SeriesMove (Letter (P s-P t)) (g s) n
  have hA := hb.2.1
  have e : 0 ≤ A := zero_le_one.trans hA
  have h : 0 ≤ M := zero_le_one.trans hM
  have hh (s) (hs : s ∈ lowerNodes t) : (p s).IsHomogeneous n :=
    move_hom _ (letter_hom _) _ (old_jet ho ht s hs).2.1 n
  have hm (s) (hs : s ∈ lowerNodes t) : Mass (Scale 1) (p s) ≤ A^n * M^l := by
    refine (mass_move _ _ (old_jet ho ht s hs).2.2.2.2 n).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (add_nonneg zero_le_one (mass_nonneg (scale_nn zero_le_one) _)) (hb.2.2.1 s t) _) (by positivity)
  obtain ⟨q,hq,hq',he⟩ := hb.2.2.2.2 (lowerNodes t) n l p (A^n*M^l)
    (by positivity) hh hm (grid_compatible hp ho ht n)
  have hi := diff_idem (hp.1 ∅) (hp.1 t) (hp.2.1 ∅ t (empty_subset _))
  refine ⟨_,sand_hom (P t-P ∅) (P t-P ∅) hq,sand_repeat hi _,?_,?_⟩
  · exact (hb.2.2.2.1 t n q hq).trans
      ((mul_le_mul_of_nonneg_left hq' (pow_nonneg e _)).trans (raise_bound hn hl hA hM))
  intro s hs
  exact project_node (hp.1 ∅) (hp.1 t) (hp.1 s) (hp.2.1 ∅ s (empty_subset _))
    (hp.2.1 s t (lower_spec.mp hs).1) (old_jet ho ht s hs).2.2.1 (he s hs)


end LocalPolynomialInterpolation
