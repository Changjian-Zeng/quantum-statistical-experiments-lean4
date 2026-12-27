import OuterComparison.OuterOrder
import OuterComparison.OrderCutLimit

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

def OuterReturn (X : τ → Sq I) (Y : τ → Sq J) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (K : τ → Sq H),
    (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

theorem outer_exact_return (o : τ) (hx : ∀ i, IsQuantumState (X i))
    (h : Exact X Y) : OuterReturn X Y :=
  ⟨I,inferInstance,inferInstance,fun _ => X o,fun _ => hx o,fun _ _ => rfl,
    exact_kron h (exact_id (fun _ => X o))⟩

theorem outer_return_near (hy : ∀ i, IsQuantumState (Y i)) (o : τ) (h : OuterReturn X Y) :
    ∀ ε : ℝ, 0 < ε → NearCommonReturn X Y hy o ε := by
  obtain ⟨H,f,d,K,hk,hs,e⟩ := h
  intro ε hε
  refine ⟨H,f,d,K,hk,hs,Y,hy,rfl,fun i => lt_of_le_of_lt ?_ hε,e⟩
  exact (outer_test_iff (hy i) (hy i)).mpr (fun E _ => by simp)

theorem outer_near_rule (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : OuterProjection (X o) P) (hq : OuterProjection (Y o) Q)
    (h : ∀ ε : ℝ, 0 < ε → NearCommonReturn X Y hy o ε) :
    OuterRule (fun i => P * X i * P) (fun i => Q * Y i * Q) := by
  apply outer_order_limit (C := fun i => P * X i * P) (Q := Q) hy
  intro ε hε
  obtain ⟨H,f,d,K,hk,hs,Z,hz,e,g,he⟩ := h ε hε
  exact ⟨Z,hz,g,outer_comparison hx hz hp hq.1 hq.2.1 (by rw [e,hq.2.2.1]) hk hs he⟩

theorem outer_mass_origin (m : OuterModel X Y o P Q) : outerMass P X o = 0 := by
  rw [outerMass,m.sourceProjection.2.2.1,trace_zero,Complex.zero_re]

omit [DecidableEq J] in
theorem outer_mix_zero (R D : Sq J) : outerMix R 0 D = R := by simp [outerMix]

omit [DecidableEq J] in
theorem outer_mix_formula (R : Sq J) (p : ℝ) (D : Sq J) :
    outerMix R p D = (1 - (p • D).trace.re) • R + p • D := by
  rw [outerMix,trace_smul,Complex.smul_re,smul_eq_mul]

theorem outer_model_prepare (m : OuterModel X Y o P Q) (hd : D ∈ outerDomain Q) :
    Exact X (fun i => outerMix (Y o) (outerMass P X i) D) :=
  outer_prepare m.input m.sourceProjection.1 m.sourceProjection.2.1 (m.target o) hd.1 hd.2.1

theorem outer_model_state (m : OuterModel X Y o P Q) (hd : D ∈ outerDomain Q) (i : τ) :
    IsQuantumState (outerMix (Y o) (outerMass P X i) D) :=
  outer_prepared_state m.input m.sourceProjection.1 m.sourceProjection.2.1
    (m.target o) hd.1 hd.2.1 i

theorem outer_model_exact (m : OuterModel X Y o P Q) (hd : D ∈ outerDomain Q)
    (he : ∀ i, Q * Y i * Q = outerMass P X i • D) : Exact X Y := by
  have e : (fun i => outerMix (Y o) (outerMass P X i) D) = Y := by
    funext i
    rw [outer_mix_formula,← he i]
    exact (m.interior i).symm
  exact e ▸ outer_model_prepare m hd

/-- No closure of channels or bound on the auxiliary dimension is needed. -/
theorem outer_criterion (m : OuterModel X Y o P Q) :
    (Exact X Y ↔ OuterReturn X Y) ∧
    (Exact X Y ↔ ∀ ε : ℝ, 0 < ε → NearCommonReturn X Y m.target o ε) ∧
    (Exact X Y ↔ OuterRule (fun i => P * X i * P) (fun i => Q * Y i * Q)) ∧
    (Exact X Y ↔ ∃ D ∈ outerDomain Q, ∀ i, Q * Y i * Q = outerMass P X i • D) := by
  have a := outer_exact_return (Y := Y) o m.input
  have b := outer_return_near (X := X) m.target o
  have c := outer_near_rule m.input m.target m.sourceProjection m.targetProjection
  have d := outer_factor m m.target
  have e : (∃ D ∈ outerDomain Q, ∀ i, Q * Y i * Q = outerMass P X i • D) → Exact X Y := by
    rintro ⟨D,hd,h⟩
    exact outer_model_exact m hd h
  exact ⟨⟨a,fun h => e (d (c (b h)))⟩,⟨fun h => b (a h),fun h => e (d (c h))⟩,
    ⟨fun h => c (b (a h)),fun h => e (d h)⟩,⟨fun h => d (c (b (a h))),e⟩⟩

end QuantumCommon
