import QuantumCommon.CenterProduct

namespace QuantumCommon
open CatalystCenterPetz
variable {h a b d : ℕ} {K : Experiment h d} {X : Experiment h a} {Y : Experiment h b}

/-- For a shared-support source, all catalyst tests reduce to ordinary
two-row experiments on the original rows. The successful channels and
lengths for these pairs need not coincide. -/
theorem shared_pair_criterion (hb : 0 < b) (hd : 0 < d) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    0 < catalyticAsymptoticRate X Y K ↔
      ∀ i j, CoupledRows K i j → 0 < subsetAsymptoticRate {i,j} X Y := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  constructor
  · intro hp i j hij
    obtain ⟨q,h1,h2⟩ := (coactive_iff_coupled hk D i j).mpr hij
    rw [shared_center_rate hb hx he hy hk D] at hp
    have hq : 0 < subsetAsymptoticRate (D.activeSet q) X Y := hp.trans_le (iInf_le _ q)
    obtain ⟨n,hn,Φ,hΦ⟩ := (active_positive_one hx hy _).mp hq
    refine (active_positive_one hx hy _).mpr ⟨n,hn,Φ,?_⟩
    rintro ⟨t,ht⟩
    refine hΦ ⟨t,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact h1
    · exact h2
  · intro ht
    have pair (i j : Fin h) (e : Coactive D i j) :
        (X i = X j → Y i = Y j) ∧
        LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin := by
      have u := active_support_tests hx hy _ (ht i j ((coactive_iff_coupled hk D i j).mp e))
      let p : ↥({i,j} : Finset (Fin h)) := ⟨i,by simp⟩
      let q : ↥({i,j} : Finset (Fin h)) := ⟨j,by simp⟩
      exact ⟨u.1 p q,le_antisymm (u.2.1 p q (he i j).le) (u.2.1 q p (he j i).le)⟩
    exact fixed_positive_of_coactive hb hx hy hk D
      (fun i j e => (pair i j e).1) (fun i j e => (pair i j e).2)

end QuantumCommon
