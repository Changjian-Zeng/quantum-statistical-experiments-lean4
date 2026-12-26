import QuantumCommon.CenterComparison

namespace QuantumCommon
open CatalystCenterPetz
variable {h d e : ℕ} {K : Experiment h d} {L : Experiment h e}

theorem coactive_diag (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (i : Fin h) : Coactive D i i := by
  by_contra hn
  have hp : ∀ j, D.toCentralDecomp.P j * K i = 0 := by
    intro j
    by_contra hm
    have ha : i ∈ D.activeSet j :=
      (CatalystCentralDecomp.mem_activeSet_iff hk D.toCentralDecomp j i).mpr hm
    exact hn ⟨j,ha,ha⟩
  have he := D.toCentralDecomp.P_sum
  have hz : K i = 0 := by
    calc
      K i = (∑ j, D.toCentralDecomp.P j) * K i := by rw [he,Matrix.one_mul]
      _ = 0 := by rw [Matrix.sum_mul]; simp [hp]
  have ht := ((center_valid_iff K).mp hk i).2
  rw [hz,Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- A two-valued diagonal source identifies exactly the selected pair in
the fibre of the marked hypothesis. -/
noncomputable def probeSource (i j : Fin h) : Experiment h 2 :=
  fun t => fullFlag (decide (t = i ∨ t = j))

noncomputable def probeTarget (i : Fin h) : Experiment h 2 :=
  fun t => fullFlag (decide (t = i))

theorem probe_source_valid (i j : Fin h) : IsValidExperiment (probeSource i j) :=
  (center_valid_iff _).mpr (fun _ => full_flag_valid _)

theorem probe_target_valid (i : Fin h) : IsValidExperiment (probeTarget i) :=
  (center_valid_iff _).mpr (fun _ => full_flag_valid _)

theorem probe_exact (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) {i j : Fin h} (hij : i ≠ j) :
    0 < catalyticAsymptoticRate (probeSource i j) (probeTarget i) K ↔ ¬ Coactive D i j := by
  rw [shared_fixed_positive (by decide) (probe_source_valid i j)
    (fun p q => by simp only [probeSource,full_flag_top]) (probe_target_valid i) hk D]
  constructor
  · intro hp he
    have heq : probeSource i j i = probeSource i j j := by simp [probeSource]
    have hbad := hp.1 i j he heq
    exact full_flag_ne (by simpa [probeTarget,hij.symm] using hbad)
  · intro hno
    have aux (q : Fin h) (e : Coactive D i q) (eq : probeSource i j i = probeSource i j q) :
        q = i := by
      by_contra hqi
      have hqj : q ≠ j := fun hh => hno (hh ▸ e)
      exact full_flag_ne (by simpa [probeSource,hqi,hqj] using eq)
    refine ⟨?_,fun _ _ _ => by simp only [probeTarget,full_flag_top]⟩
    intro p q e eq
    by_cases hp : p = i
    · subst p
      rw [aux q e eq]
    by_cases hq : q = i
    · subst q
      obtain ⟨j',h1,h2⟩ := e
      exact (hp (aux p ⟨j',h2,h1⟩ eq.symm)).elim
    simp [probeTarget,hp,hq]

def PositiveDominates (L : Experiment h e) (K : Experiment h d) : Prop :=
  ∀ {a b : ℕ}, 0 < b → ∀ (X : Experiment h a) (Y : Experiment h b),
    IsValidExperiment X → IsValidExperiment Y →
    (∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) →
    0 < catalyticAsymptoticRate X Y K → 0 < catalyticAsymptoticRate X Y L

theorem dominates_iff_coactive (hk : IsValidExperiment K) (hl : IsValidExperiment L)
    (D : MinimalCatalystCentralDecomp K) (E : MinimalCatalystCentralDecomp L) :
    PositiveDominates L K ↔ ∀ i j, Coactive E i j → Coactive D i j := by
  constructor
  · intro tr i j e
    by_cases hij : i = j
    · subst j
      exact coactive_diag hk D i
    by_contra hn
    have hp := (probe_exact hk D hij).mpr hn
    exact (probe_exact hl E hij).mp (tr (by decide) _ _ (probe_source_valid i j)
      (probe_target_valid i) (fun p q => by simp only [probeSource,full_flag_top]) hp) e
  · intro f a b hb X Y hx hy he hp
    obtain ⟨p,q⟩ := (shared_fixed_positive hb hx he hy hk D).mp hp
    apply (shared_fixed_positive hb hx he hy hl E).mpr
    exact ⟨fun i j e => p i j (f i j e),fun i j t => q i j (Relation.EqvGen.mono f i j t)⟩

theorem coactive_canonical (hk : IsValidExperiment K) (D E : MinimalCatalystCentralDecomp K) :
    Coactive D = Coactive E := by
  have h : PositiveDominates K K := fun _ _ _ _ _ _ hp => hp
  exact funext fun i => funext fun j => propext
    ⟨(dominates_iff_coactive hk hk E D).mp h i j,(dominates_iff_coactive hk hk D E).mp h i j⟩

end QuantumCommon
