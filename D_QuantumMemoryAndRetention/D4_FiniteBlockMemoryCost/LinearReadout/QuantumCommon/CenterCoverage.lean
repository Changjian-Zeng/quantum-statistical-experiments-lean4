import QuantumCommon.CenterRestriction

namespace QuantumCommon
open CatalystCenterPetz
variable {h d k : ℕ} {K : Experiment h d}

/-- An edge must survive somewhere, but different edges can be retained by
different restrictions. Loops impose no requirements on valid experiments. -/
def EdgeCoverage (K : Experiment h d) (k : ℕ) : Prop :=
  ∀ i j, i ≠ j → CoupledRows K i j →
    ∃ m ≤ k, ∃ f : Fin m → Fin h, Function.Injective f ∧
      ∃ p q, f p = i ∧ f q = j ∧ CoupledRows (K ∘ f) p q

def CatalystTest (K : Experiment h d) (k : ℕ) : Prop :=
  ∀ {a b : ℕ}, 0 < b → ∀ (X : Experiment h a) (Y : Experiment h b),
    IsValidExperiment X → IsValidExperiment Y →
    (∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) →
    RestrictionPass X Y K k → 0 < catalyticAsymptoticRate X Y K

theorem probe_pass_of_missing (hd : 0 < d) (hk : IsValidExperiment K)
    (i j : Fin h) (miss : ∀ m ≤ k, ∀ f : Fin m → Fin h, Function.Injective f →
      ∀ p q, f p = i → f q = j → ¬ CoupledRows (K ∘ f) p q) :
    RestrictionPass (probeSource i j) (probeTarget i) K k := by
  intro m hm f hf
  have hv : IsValidExperiment (K ∘ f) := fun p => hk (f p)
  apply (pointwise_catalyst_iff (X := probeSource i j ∘ f) (Y := probeTarget i ∘ f)
    (by decide) hd (fun t => probe_source_valid _ _ (f t))
    (fun _ _ => by simp only [Function.comp_apply,probeSource,full_flag_top])
    (fun t => probe_target_valid _ (f t)) hv).mpr
  intro p q e
  refine ⟨?_,by simp only [Function.comp_apply,probeTarget,full_flag_top]⟩
  have aux (s t : Fin m) (he : CoupledRows (K ∘ f) s t) (hs : f s = i) (ht : f t ≠ i)
      (eq : probeSource i j (f s) = probeSource i j (f t)) : False := by
    by_cases hh : f t = j
    · exact miss m hm f hf s t hs hh he
    exact full_flag_ne (by simpa [probeSource,hs,ht,hh] using eq)
  intro eq
  by_cases hp : f p = i
  · by_cases hq : f q = i
    · simp only [Function.comp_apply,hp,hq]
    exact (aux p q e hp hq eq).elim
  by_cases hq : f q = i
  · obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd (K ∘ f)
    obtain ⟨t,h1,h2⟩ := (coactive_iff_coupled hv D p q).mpr e
    exact (aux q p ((coactive_iff_coupled hv D q p).mp ⟨t,h2,h1⟩) hq hp eq.symm).elim
  simp [probeTarget,hp,hq]

theorem catalyst_test_iff_coverage (hd : 0 < d) (hk : IsValidExperiment K) :
    CatalystTest K k ↔ EdgeCoverage K k := by
  constructor
  · intro h i j hij hc
    by_contra! miss
    have u := probe_pass_of_missing hd hk i j (k := k) miss
    have v := h (by decide) _ _ (probe_source_valid i j) (probe_target_valid i)
      (fun _ _ => by simp only [probeSource,full_flag_top]) u
    exact (probe_coupled hd hk hij).mp v hc
  · intro cov a b hb X Y hx hy he ht
    apply (pointwise_catalyst_iff hb hd hx he hy hk).mpr
    intro i j hc
    by_cases hij : i = j
    · subst j
      exact ⟨fun _ => rfl,rfl⟩
    obtain ⟨m,hm,f,hf,p,q,rfl,rfl,hpq⟩ := cov i j hij hc
    exact (pointwise_catalyst_iff (X := X ∘ f) (Y := Y ∘ f) (K := K ∘ f) hb hd
      (fun t => hx (f t)) (fun u v => he (f u) (f v)) (fun t => hy (f t))
      (fun t => hk (f t))).mp (ht m hm f hf) p q hpq

/-- All the quantifiers on auxiliary experiments concern the given dimension d.
The same d-dimensional catalyst is restricted along with the other two experiments. -/
def DimensionTest (d k : ℕ) : Prop :=
  ∀ {h : ℕ} (K : Experiment h d), IsValidExperiment K → CatalystTest K k

theorem dimension_test_upper (hd : 0 < d) (hle : d+1 ≤ k) : DimensionTest d k := by
  intro h K hk
  apply (catalyst_test_iff_coverage hd hk).mpr
  intro i j _ e
  obtain ⟨m,hm,h⟩ := coupled_small hk e
  exact ⟨m,hm.trans hle,h⟩

end QuantumCommon
