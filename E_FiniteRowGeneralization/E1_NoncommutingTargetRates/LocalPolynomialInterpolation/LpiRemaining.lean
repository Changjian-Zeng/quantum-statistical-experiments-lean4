import LpiTerms

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {u g : ℕ} {A B : ∀ n, Sq (Fin n → D)} {H : Sq D}
theorem expansion_by_size {L : Sq (Fin u → D)}
    (h : Lᴴ * L - 1 = ∑ s : Finset (Fin u) with 0 < s.card ∧ s.card ≤ g, localTerm A s) :
    Lᴴ * L - 1 = ∑ q ∈ Icc 1 g, ∑ s : Finset (Fin u) with s.card = q, localTerm A s := by
  let S := univ.filter (fun s : Finset (Fin u) => 0 < s.card ∧ s.card ≤ g)
  have hm (s : Finset (Fin u)) (hs : s ∈ S) : s.card ∈ Icc 1 g :=
    Finset.mem_Icc.mpr (mem_filter.mp hs).2
  rw [h,← Finset.sum_fiberwise_of_maps_to hm (localTerm A)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_Icc.mp hq
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [S,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨e.symm ▸ hq',e⟩⟩

theorem remaining_effect (hs : ∀ j, SlotSymm (A j)) (S : Finset (Fin u))
    (e : Fin n ≃ ↥(Sᶜ : Finset (Fin u))) {L : Sq (Fin n → D)}
    (h : Lᴴ * L - 1 = ∑ s : Finset (Fin n) with 0 < s.card ∧ s.card ≤ g, localTerm A s) :
    (effLift Sᶜ e L)ᴴ * effLift Sᶜ e L =
      1 + ∑ t : Finset (Fin u) with Disjoint S t ∧ 1 ≤ t.card ∧ t.card ≤ g, localTerm A t := by
  have eq : Lᴴ * L =
      (∑ s : Finset (Fin n) with 0 < s.card ∧ s.card ≤ g, localTerm A s) + 1 :=
    sub_eq_iff_eq_add.mp h
  have ha (X : Sq (Fin n → D)) : effLift Sᶜ e (X+1) = effLift Sᶜ e X + 1 := by
    conv_rhs => rhs; rw [← eff_lift_one Sᶜ e]
    ext x y
    simp only [eff_lift_apply,Matrix.add_apply]
    split <;> simp
  rw [← eff_lift_star,← eff_lift_mul,eq,ha,add_comm]
  congr 1
  let f (t : Finset (Fin u)) := if 1 ≤ t.card ∧ t.card ≤ g then localTerm A t else 0
  have he : (Sᶜ : Finset (Fin u)).powerset =
      univ.filter (fun t : Finset (Fin u) => Disjoint S t) := by
    ext t
    simp only [mem_powerset,subset_compl_iff_disjoint_left,mem_filter,mem_univ,true_and]
  have he' := eff_map_sum (Sᶜ : Finset (Fin u)) e f
  rw [he] at he'
  unfold f at he'
  conv_rhs at he' => rw [← Finset.sum_filter,Finset.filter_filter]
  rw [← he',Finset.sum_filter,eff_lift_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [card_map]
  by_cases he : 1 ≤ s.card ∧ s.card ≤ g
  · simp only [show 0 < s.card ∧ s.card ≤ g from he,he,and_self,ite_true,eff_lift_term hs]
  · simp only [show ¬(0 < s.card ∧ s.card ≤ g) from he,he,ite_false,eff_lift_zero]


end LocalPolynomialInterpolation
