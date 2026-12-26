import QuantumCommon.CenterCoverage

/-! Exact positivity with a specified pairwise nonorthogonal catalyst. -/
namespace QuantumCommon
open CatalystCenterPetz Matrix
variable {h a b d k : ℕ} {X : Experiment h a} {Y : Experiment h b} {K : Experiment h d}

theorem overlap_coupled (hk : IsPairwiseNonOrthogonal K) (i j : Fin h) :
    CoupledRows K i j := by
  refine ⟨1,StarGen.one,?_⟩
  rw [Matrix.mul_one]
  intro e
  have ht := hk.2.2 i j
  rw [e,Matrix.trace_zero,Complex.zero_re] at ht
  exact lt_irrefl _ ht

theorem overlap_positive_iff (hb : 0 < b) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsPairwiseNonOrthogonal K) :
    0 < catalyticAsymptoticRate X Y K ↔ 0 < unassistedAsymptoticRate X Y := by
  have : NeZero b := ⟨hb.ne'⟩
  rw [pointwise_catalyst_iff hb hk.1 hx he hy hk.2.1,rate_positive_iff_tests hx hy]
  exact ⟨fun p => tests_of_common_range ((center_valid_iff Y).mp hy)
    (fun i j => (p i j (overlap_coupled hk i j)).1)
    (fun i j => (p i j (overlap_coupled hk i j)).2),
    fun p i j _ => ⟨p.1 i j,le_antisymm (p.2.1 i j (he i j).le) (p.2.1 j i (he j i).le)⟩⟩

theorem missing_singletons {i j : Fin h} (hne : i ≠ j) (hc : CoupledRows K i j)
    (hcov : EdgeCoverage K k) : 2 ≤ k := by
  obtain ⟨m,hm,f,_,p,q,hp,hq,_⟩ := hcov i j hne hc
  by_contra! h
  have he : p = q := by omega
  exact hne (hp.symm.trans ((congrArg f he).trans hq))

theorem overlap_test_iff (hk : IsPairwiseNonOrthogonal K) :
    CatalystTest K k ↔ h ≤ 1 ∨ 2 ≤ k := by
  rw [catalyst_test_iff_coverage hk.1 hk.2.1]
  constructor
  · intro hc
    by_cases hh : h ≤ 1
    · exact Or.inl hh
    let i : Fin h := ⟨0,by omega⟩
    let j : Fin h := ⟨1,by omega⟩
    exact Or.inr (missing_singletons (by simp [i,j] : i ≠ j) (overlap_coupled hk i j) hc)
  · intro hu i j hij _
    rcases hu with hh | ht
    · exact (hij (by omega)).elim
    let f : Fin 2 → Fin h := fun p => if p = 0 then i else j
    have hf : Function.Injective f := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [f,hij,hij.symm]
    have hp : IsPairwiseNonOrthogonal (K ∘ f) :=
      ⟨hk.1,fun p => hk.2.1 (f p),fun p q => hk.2.2 (f p) (f q)⟩
    exact ⟨2,ht,f,hf,0,1,rfl,by simp [f],overlap_coupled hp 0 1⟩

theorem overlap_least_test (hk : IsPairwiseNonOrthogonal K) (hh : 2 ≤ h) :
    IsLeast {k | CatalystTest K k} 2 := by
  refine ⟨(overlap_test_iff hk).mpr (Or.inr le_rfl),fun k hm => ?_⟩
  exact ((overlap_test_iff hk).mp hm).resolve_left (by omega)

end QuantumCommon
