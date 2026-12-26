import WedgeCard

noncomputable section
namespace ExteriorPowers

theorem prefix_bound {d k : ℕ} (h : k ≤ d) {x : Fin d → ℝ} (p : ∀ i, 0 < x i)
    (m : Antitone x) (s : WedgeIndex (Fin d) k) :
    ∏ i ∈ s.val, x i ≤ ∏ i : Fin k, x (Fin.castLE h i) := by
  rw [← Finset.map_orderEmbOfFin_univ s.val s.property, Finset.prod_map]
  apply Finset.prod_le_prod₀ (fun i _ => (p _).le)
  intro i hi
  clear hi
  apply m
  let e := s.val.orderEmbOfFin s.property
  change i.val ≤ (e i).val
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (Fin.lt_def.mp (e.strictMono Fin.castSucc_lt_succ)))

theorem prefix_witness {d k : ℕ} (h : k ≤ d) (x : Fin d → ℝ) :
    ∃ s : WedgeIndex (Fin d) k, ∏ i ∈ s.val, x i = ∏ i : Fin k, x (Fin.castLE h i) :=
  ⟨wedgeRange (Fin.castLEEmb h), Finset.prod_map Finset.univ (Fin.castLEEmb h) x⟩

end ExteriorPowers
#print axioms ExteriorPowers.prefix_bound
#print axioms ExteriorPowers.prefix_witness
