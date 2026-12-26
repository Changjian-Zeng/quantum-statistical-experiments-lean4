import QuantumSynergy.Comparison

namespace QuantumSynergy
open MultiHypCatalysis
open scoped ENNReal

variable {s d : ℕ}

theorem uniform_separation {L : Experiment 6 d} (sep : Separates L) :
    ∃ (j : ℕ) (J : Experiment 6 j), IsPairwiseNonOrthogonal J ∧ CommonEquality J ∧
      CatalystCenterPetz.catalyticAsymptoticRate (sourceAt 30 6) (targetAt 30 6)
        (expTensor (trivialOneDimExp 6) J) < ENNReal.ofReal (1/32) ∧
      1 ≤ CatalystCenterPetz.catalyticAsymptoticRate (sourceAt 30 6) (targetAt 30 6)
        (expTensor L J) := by
  obtain ⟨j,J,hj,eq,_,bound⟩ := sep
  exact ⟨j,J,hj,eq,(bound 30).1.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)),(bound 30).2⟩

theorem fails_test {L : Experiment 6 d} (sep : Separates L) (q : ℕ) :
    ¬ FutureTest (· ≥ ·) L q := by
  obtain ⟨j,J,hj,_,_,bound⟩ := sep
  intro all
  have small : ENNReal.ofReal (1 / ((q:ℝ) + 3)) < 1 := by
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < q + 3)]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  exact (not_lt_of_ge ((bound q).2.trans (all J hj))) ((bound q).1.trans_lt small)

theorem physical_reduction (hs : 1 ≤ s) (g : Fin s → WordPair) (w : WordPair) (q : ℕ) :
    let L := catalystOfF2ProdWord hs g w
    (Future Eq L ↔ w ∉ f2ProdSubgroup g) ∧
    (Future (· ≥ ·) L ↔ w ∉ f2ProdSubgroup g) ∧
    (FutureTest Eq L q ↔ w ∉ f2ProdSubgroup g) ∧
    (FutureTest (· ≥ ·) L q ↔ w ∉ f2ProdSubgroup g) ∧
    (Separates L ↔ w ∈ f2ProdSubgroup g) := by
  let L := catalystOfF2ProdWord hs g w
  have yes (hn : w ∉ f2ProdSubgroup g) : Future Eq L := by
    have red := six_hyp_universal_catalysis_undecidability_reduction hs g
    intro j J hj valid a b hb X hx he inj Y hy
    exact future_of_subsets L (red.1 w).1 (red.2.1 w hn).2.1 J hj valid hb X hx he inj Y hy
  have ge (e : Future Eq L) : Future (· ≥ ·) L := by
    intro j J hj valid a b hb X hx he inj Y hy
    exact (e J hj valid hb X hx he inj Y hy).ge
  have test (e : FutureTest (· ≥ ·) L q) : w ∉ f2ProdSubgroup g :=
    fun hm => fails_test (separation_of_mem hs g w hm) q e
  refine ⟨⟨fun eq => test (on_test _ (ge eq) q),yes⟩,
    ⟨fun eq => test (on_test _ eq q),fun hn => ge (yes hn)⟩,
    ⟨fun e => test (by intro j J hj; exact (e J hj).ge),fun hn => on_test _ (yes hn) q⟩,
    ⟨test,fun hn => on_test _ (ge (yes hn)) q⟩,
    ⟨?_,separation_of_mem hs g w⟩⟩
  intro sep
  by_contra hn
  exact fails_test sep q (on_test _ (ge (yes hn)) q)

/-- This is a reduction between predicates. It does not assume a computable
presentation of arbitrary complex matrices or a subgroup oracle. -/
theorem boolean_transfer (hs : 1 ≤ s) (g : Fin s → WordPair) (q : ℕ)
    (check : SOGroup 6 ℚ → Bool)
    (spec : let E := fun T : SOGroup 6 ℚ =>
        sixBlockExp hs (fun j => f2ProdToSO6Real (g j)) (SOGroup.ratToReal T)
      (∀ T, check T = true ↔ Future Eq (E T)) ∨
      (∀ T, check T = true ↔ Future (· ≥ ·) (E T)) ∨
      (∀ T, check T = true ↔ FutureTest Eq (E T) q) ∨
      (∀ T, check T = true ↔ FutureTest (· ≥ ·) (E T) q)) (w : WordPair) :
    (!(check (f2ProdToSO6 w))) = true ↔ w ∈ f2ProdSubgroup g := by
  obtain ⟨a,b,c,d,_⟩ := physical_reduction hs g w q
  have e : check (f2ProdToSO6 w) = true ↔ w ∉ f2ProdSubgroup g := by
    rcases spec with v | v | v | v
    · exact (v _).trans a
    · exact (v _).trans b
    · exact (v _).trans c
    · exact (v _).trans d
  simpa using not_congr e

end QuantumSynergy
