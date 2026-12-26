import QuantumSynergy.Represented

namespace QuantumSynergy
open MultiHypCatalysis
open scoped ENNReal
variable {s d : ℕ}

def RationalGap (L : Experiment 6 d) : Prop :=
  ∃ (j : ℕ) (J : Experiment 6 j), RatExp J ∧ IsPairwiseNonOrthogonal J ∧ CommonEquality J ∧
    Simultaneous (expTensor L J) ∧ ∀ q : ℕ,
      CatalystCenterPetz.catalyticAsymptoticRate (sourceAt q 6) (targetAt q 6)
        (expTensor (trivialOneDimExp 6) J) ≤ ENNReal.ofReal (1 / ((q : ℝ) + 3)) ∧
      1 ≤ CatalystCenterPetz.catalyticAsymptoticRate (sourceAt q 6) (targetAt q 6)
        (expTensor L J)

def RationalTest (rel : ℝ≥0∞ → ℝ≥0∞ → Prop) (L : Experiment 6 d) (q : ℕ) : Prop :=
  ∀ {j : ℕ} (J : Table 6 j), IsPairwiseNonOrthogonal (interpret J) →
    rel (CatalystCenterPetz.catalyticAsymptoticRate (interpret (inCode q 6)) (interpret (outCode q 6))
      (expTensor (trivialOneDimExp 6) (interpret J)))
      (CatalystCenterPetz.catalyticAsymptoticRate (interpret (inCode q 6)) (interpret (outCode q 6))
        (expTensor L (interpret J)))

theorem rational_gap (hs : 1 ≤ s) (g : Fin s → WordPair) (w : WordPair)
    (L : Experiment 6 d) (rep : Represents L (catalystOfF2ProdWord hs g w))
    (mem : w ∈ f2ProdSubgroup g) : RationalGap L := by
  obtain ⟨j,J,rj,hj,wj,wk,miss⟩ := rational_partner hs _
    _ ((f2ProdSubgroup_mem_iff_so6Real g w).mp mem) L rep.2.2
  have base : CommonEquality (expTensor (trivialOneDimExp 6) J) :=
    (semantic_iff (by decide) _ (joint_nonorth _ _ trivial_nonorth hj)).mpr wk
  have prod := joint_nonorth _ _ rep.2.1 hj
  have bad : ¬ CommonEquality (expTensor L J) := fun good =>
    miss ((semantic_iff (by decide) _ prod).mp good)
  refine ⟨j,J,rj,hj,(semantic_iff (by decide) _ hj).mpr wj,
    (simultaneous_iff (by decide) _ prod).mpr bad,fun q => ?_⟩
  obtain ⟨hx,inj,hy⟩ := task_states q (by decide : 3 ≤ 6)
  rw [base (by decide) _ hx.isValid (faithful_ranges hx) inj _ hy.isValid]
  obtain ⟨a,b⟩ := scalable_test q (by decide) _ prod
  exact ⟨scalable_cap q (by decide),b.mp (a.mp bad)⟩

theorem gap_refutes {L : Experiment 6 d} (gap : RationalGap L) (q : ℕ) :
    ¬ RationalTest (· ≥ ·) L q := by
  obtain ⟨j,J,rj,hj,_,_,bound⟩ := gap
  obtain ⟨T,rfl⟩ := (table_iff J).mp rj
  intro test
  have cmp := test T hj
  rw [in_spec,out_spec] at cmp
  have small : ENNReal.ofReal (1 / ((q:ℝ) + 3)) < 1 := by
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < q + 3)]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  exact (not_lt_of_ge ((bound q).2.trans cmp)) ((bound q).1.trans_lt small)

theorem restrict_to_tables (rel : ℝ≥0∞ → ℝ≥0∞ → Prop)
    (L : Experiment 6 d) (q : ℕ) (e : Future rel L) : RationalTest rel L q := by
  intro j J hj
  rw [in_spec,out_spec]
  exact on_test rel e q (interpret J) hj

theorem rational_reduction (hs : 1 ≤ s) (g : Fin s → WordPair) (w : WordPair)
    (L : Experiment 6 d) (rep : Represents L (catalystOfF2ProdWord hs g w)) (q : ℕ) :
    (Future Eq L ↔ w ∉ f2ProdSubgroup g) ∧
    (Future (· ≥ ·) L ↔ w ∉ f2ProdSubgroup g) ∧
    (RationalTest Eq L q ↔ w ∉ f2ProdSubgroup g) ∧
    (RationalTest (· ≥ ·) L q ↔ w ∉ f2ProdSubgroup g) ∧
    (RationalGap L ↔ w ∈ f2ProdSubgroup g) := by
  have yes (hn : w ∉ f2ProdSubgroup g) : Future Eq L := by
    have red := six_hyp_universal_catalysis_undecidability_reduction hs g
    intro j J hj v a b hb X hx he inj Y hy
    exact universal_transfer rep (red.2.1 w hn).2.1 J hj v hb X hx he inj Y hy
  have ge (e : Future Eq L) : Future (· ≥ ·) L := by
    intro j J hj valid a b hb X hx he inj Y hy
    exact (e J hj valid hb X hx he inj Y hy).ge
  have test (e : RationalTest (· ≥ ·) L q) : w ∉ f2ProdSubgroup g :=
    fun hm => gap_refutes (rational_gap hs g w L rep hm) q e
  refine ⟨⟨fun eq => test (restrict_to_tables _ L q (ge eq)),yes⟩,
    ⟨fun eq => test (restrict_to_tables _ L q eq),fun hn => ge (yes hn)⟩,
    ⟨fun e => test (by intro j J hj; exact (e J hj).ge),
      fun hn => restrict_to_tables _ L q (yes hn)⟩,
    ⟨test,fun hn => restrict_to_tables _ L q (ge (yes hn))⟩,
    ⟨?_,rational_gap hs g w L rep⟩⟩
  intro sep
  by_contra hn
  exact gap_refutes sep q (restrict_to_tables _ L q (ge (yes hn)))

end QuantumSynergy
