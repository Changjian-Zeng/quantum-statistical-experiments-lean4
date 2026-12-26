import QuantumSpectral.LinearPeakFidelity
import QuantumSpectral.LengthCost

/-! Distance and fidelity profiles. Capped logarithms include the orthogonal case. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

def topOverlap (A : Space m) (T : Set (Space m)) : ℝ :=
  sSup (rootFidelity A '' T)

def distTo (A : Space m) (T : Set (Space m)) : ℝ :=
  sInf (traceLength A '' T)

theorem maximal_overlap (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) :
    IsGreatest (rootFidelity A '' T) (topOverlap A T) := by
  obtain ⟨Z,hz,h⟩ := rootFidelity_attained ha.1 ht.1 (fun C hc => (ht.2 C hc).1) ct
  have g : IsGreatest (rootFidelity A '' T) (rootFidelity A Z) := by
    refine ⟨⟨Z,hz,rfl⟩,?_⟩
    rintro _ ⟨W,hw,rfl⟩
    exact h W hw
  rwa [topOverlap,g.csSup_eq]

theorem distTo_nonneg (A : Space m) (ht : StateFamily T) : 0 ≤ distTo A T := by
  apply le_csInf (ht.1.image _)
  rintro _ ⟨Z,_,rfl⟩
  exact traceLength_nonneg _ _

theorem distTo_le (A : Space m) (h : B ∈ T) : distTo A T ≤ traceLength A B := by
  apply csInf_le _ (mem_image_of_mem _ h)
  refine ⟨0,?_⟩
  rintro _ ⟨Z,_,rfl⟩
  exact traceLength_nonneg _ _

theorem length_fidelity (ha : A ∈ flatStates m) (hb : B ∈ flatStates m) :
    0 ≤ rootFidelity A B ∧ traceLength A B ^ 2 / 4 + rootFidelity A B ^ 2 ≤ 1 := by
  obtain ⟨X,hx⟩ := gram_root ha.1
  obtain ⟨Y,hy,he⟩ := (rootFidelity_max hx hb.1).1
  rw [← he]
  exact ⟨norm_nonneg _,by linarith [length_overlap ha hb hx hy]⟩

theorem profile_bound (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) :
    0 ≤ topOverlap A T ∧ distTo A T ^ 2 / 4 + topOverlap A T ^ 2 ≤ 1 := by
  obtain ⟨Z,hz,h⟩ := (maximal_overlap ha ht ct).1
  rw [← h]
  obtain ⟨n,b⟩ := length_fidelity ha (ht.2 Z hz)
  exact ⟨n,by linarith [pow_le_pow_left₀ (distTo_nonneg A ht) (distTo_le A hz) 2]⟩

theorem cappedLog_fidelity (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    cappedLog r (topOverlap A T ^ 2) ≤ r - strongRate {A} T r := by
  rw [cappedLog,neg_le,neg_sub,Real.le_log_iff_exp_le (lt_max_of_lt_left (Real.exp_pos _))]
  by_cases hp : 0 < strongRate {A} T r
  · obtain ⟨Z,hz,v⟩ := fidelity_peak ha ht ct hp
    have g := v.trans ((maximal_overlap ha ht ct).2 (mem_image_of_mem _ hz))
    have k := pow_le_pow_left₀ (Real.exp_pos _).le g 2
    rw [pow_two,← Real.exp_add,add_halves] at k
    exact le_max_of_le_right k
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (by linarith))

theorem distance_profile (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    min r (distTo A T ^ 2 / 4) ≤ cappedLog r (1 - distTo A T ^ 2 / 4) ∧
    cappedLog r (1 - distTo A T ^ 2 / 4) ≤ cappedLog r (topOverlap A T ^ 2) ∧
    cappedLog r (topOverlap A T ^ 2) ≤ r - strongRate {A} T r :=
  ⟨cappedLog_linear _ _, cappedLog_anti r (by linarith [(profile_bound ha ht ct).2]),
    cappedLog_fidelity ha ht ct r⟩

theorem cutoff (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (h : topOverlap A T ^ 2 ≤ Real.exp (-r)) : strongRate {A} T r = 0 := by
  have k := cappedLog_fidelity ha ht ct r
  rw [cappedLog,max_eq_left h,Real.log_exp,neg_neg] at k
  have s : StateFamily ({A} : Set (Space m)) := ⟨singleton_nonempty _, by rintro _ rfl; exact ha⟩
  exact le_antisymm (by linarith) (rate_nonneg s ht r)

end QuantumSpectral
