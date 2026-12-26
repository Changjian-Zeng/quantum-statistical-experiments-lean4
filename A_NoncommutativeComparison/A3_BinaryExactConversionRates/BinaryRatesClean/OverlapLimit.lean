import CriticalMix
import PhaseRateCancelSame

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

open CatalystCenterPetz

theorem strict_reduction {F H : ℕ → ℕ → Prop} (s : BlockStable F)
    (up : ∀ n m, F n m → H n m)
    (cut : ∀ n m, H n m → 0 < n → ∀ r : ℝ, 0 ≤ r → r < (m:ℝ)/n → EventuallyFloor F r)
    (r : ℝ) : EventuallyAchievesRate H r ↔ EventuallyAchievesRate F r := by
  constructor
  · intro h
    refine ⟨h.1,fun t lt => ?_⟩
    by_cases nt : t < 0
    · refine ⟨0,fun n _ => ⟨0,?_,s.empty n⟩⟩
      simpa using mul_nonpos_of_nonpos_of_nonneg nt.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    obtain ⟨u,tu,ur⟩ := exists_between lt
    obtain ⟨v,uv,vr⟩ := exists_between ur
    obtain ⟨N,b⟩ := h.2 v vr
    obtain ⟨m,w,p⟩ := b (N+1) (Nat.le_succ _)
    have pos : 0 < N+1 := Nat.succ_pos _
    have a : 0 ≤ u := (not_lt.mp nt).trans tu.le
    have e := cut _ _ p pos u a
      (uv.trans_le ((le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr w))
    exact (floor_to_strict_rate ⟨a,e⟩).2 t tu
  · rintro ⟨nn,h⟩
    refine ⟨nn,fun t lt => ?_⟩
    obtain ⟨N,b⟩ := h t lt
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,w,p⟩ := b n hn
    exact ⟨m,w,up n m p⟩

theorem limit_reduction {F H : ℕ → ℕ → Prop} (s : BlockStable F)
    (up : ∀ n m, F n m → H n m)
    (cut : ∀ n m, H n m → 0 < n → ∀ r : ℝ, 0 ≤ r → r < (m:ℝ)/n → EventuallyFloor F r) :
    asymptoticRateOf H = asymptoticRateOf F := by
  simp only [asymptoticRateOf,strict_reduction s up cut]

end ArcRates
#print axioms ArcRates.strict_reduction
#print axioms ArcRates.limit_reduction
