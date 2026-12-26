import QuantumSpectral.FamilyCriterion
import QuantumSpectral.FarThresholdCompact

/-! The candidate in the union cannot in general be made independent
of the null state. The distinction is exact at every positive threshold. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {G : Space m}

theorem candidate_at_top (ht : StateFamily T) (hg : G ∈ bareRegion T)
    (hr : 0 < r) (ha : A ∈ flatStates m) (he : strongRate {A} {G} r = r) :
    A = G := by
  obtain ⟨⟨Y,hy⟩,le⟩ := (Positive.strong_power ha (pos_of_bare hg) r r).1.mp he.ge
    1 _ (trial_trace m 1)
  change ((Real.exp r • A).trace.re)^1 ≤ Y.trace.re^1 at le
  rw [pow_one,pow_one,trace_smul,ha.2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one] at le
  rcases hy with k|⟨Z,hz,rfl⟩
  · rw [k.2,Complex.one_re] at le
    exact ((Real.one_lt_exp_iff.mpr hr).not_ge le).elim
  · have z : Z = G := hz
    subst Z
    change Real.exp r ≤ (Real.exp r • G).trace.re at le
    rw [trace_smul,Complex.smul_re,smul_eq_mul] at le
    have lo : 1 ≤ G.trace.re := by
      apply (mul_le_mul_iff_right₀ (Real.exp_pos r)).mp
      rwa [mul_one]
    have e : G.trace = 1 := Complex.ext (le_antisymm (bareRegion_trace ht hg) lo)
      (Complex.nonneg_iff.mp hg.1.trace_nonneg).2.symm
    have fam : StateFamily ({G} : Set (Space m)) :=
      ⟨singleton_nonempty _,by rintro _ rfl; exact ⟨hg.1,e⟩⟩
    exact (readback_level fam isCompact_singleton hr ha).mp he

theorem universal_candidate (ht : StateFamily T) (ct : IsCompact T) (hr : 0 < r) :
    (∃ G ∈ bareRegion T, ∀ A ∈ flatStates m,
      strongRate {A} {G} r = strongRate {A} T r) ↔ ∃ G : Space m, T = {G} := by
  constructor
  · rintro ⟨G,hg,h⟩
    have e (Y) (hy : Y ∈ T) : Y = G :=
      candidate_at_top ht hg hr (ht.2 Y hy)
        ((h Y (ht.2 Y hy)).trans ((readback_level ht ct hr (ht.2 Y hy)).mpr hy))
    obtain ⟨D,hD⟩ := ht.1
    exact ⟨G,Subset.antisymm (fun Y hy => e Y hy)
      (singleton_subset_iff.mpr ((e D hD) ▸ hD))⟩
  · rintro ⟨G,rfl⟩
    exact ⟨G,⟨(ht.2 G rfl).1, fun _ _ _ => ⟨⟨G,rfl⟩,le_rfl⟩⟩,fun _ _ => rfl⟩

end QuantumSpectral
