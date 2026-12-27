import NearOrdinary
import PureBoundary

/-! On a common target support the weak approximation threshold is exact.
The source states may have arbitrary supports. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped Kronecker

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J}

private theorem common_target_transfer [Fintype ι] {D : Type} [Fintype D] [DecidableEq D]
    {B : ι → Sq D} (hy : ∀ i, IsQuantumState (Y i)) (yb : Exact Y B)
    (h : WeakApprox X Y) : WeakApprox X B := by
  obtain ⟨Φ,hΦ⟩ := yb
  apply (free_near_iff_frequently X B (FixedOverhead X)).mp
  intro ε hε
  obtain ⟨Z,⟨hz,c,g⟩,hd⟩ := (free_near_iff_frequently X Y (FixedOverhead X)).mpr h ε hε
  let W := fun i => Φ.apply (Z i)
  have zw : Exact Z W := ⟨Φ,fun _ => rfl⟩
  refine ⟨W,⟨fun i => Φ.apply_isQuantumState (hz i),
    c,fun n => exact_trans (g n) (exact_power zw n)⟩,fun i => ?_⟩
  rw [← hΦ,halfTrace_sub (Φ.apply_posSemidef (hz i).1).1 (Φ.apply_posSemidef (hy i).1).1]
  apply lt_of_le_of_lt (row_channel_distance Φ (hz i) (hy i))
  rw [← halfTrace_sub]
  exact hd i

private theorem empty_target_single [IsEmpty ι] (hy : ∀ i, IsQuantumState (Y i))
    (h : AtLeastOne X Y) : Exact X Y := by
  have not_upper : (0:ℝ) ∉ upperBounds (blockSlopes (plainBlocks X Y)) :=
    fun u => zero_lt_one.not_ge (h _ u)
  unfold upperBounds at not_upper
  simp only [Set.mem_ofPred_eq,not_forall,not_le] at not_upper
  obtain ⟨_,⟨n,m,_,step,rfl⟩,pos⟩ := not_upper
  have hm : 1 ≤ m := by
    by_contra! e
    simp [show m = 0 by omega] at pos
  have copy : Exact X (fun i => tensorPowerMat (X i) n) := by
    cases isEmpty_or_nonempty I with
    | inl emp =>
      let Φ : CPTPMap I (Fin n → I) := {
        krausLen := 0
        kraus := fun _ => 0
        trace_preserving := by ext i; exact isEmptyElim i }
      exact ⟨Φ,fun i => isEmptyElim i⟩
    | inr ne => exact ⟨CPTPMap.depolarizing _ _,fun i => isEmptyElim i⟩
  exact exact_trans copy ((plain_one_iff X Y n).mp
    (exact_trans step (discard_power Y (fun i => (hy i).2) hm)))

/-- The common range may be a proper subspace of the output space. -/
theorem common_target_weak_iff [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (sy : SameRange Y) :
    WeakApprox X Y ↔ AtLeastOne X Y := by
  cases isEmpty_or_nonempty ι with
  | inl emp =>
    constructor
    · intro h
      obtain ⟨Z,_,g⟩ := h.exists
      rw [Subsingleton.elim Z Y] at g
      exact fixed_overhead_at_least_one g
    · intro h
      have xy := empty_target_single hy h
      exact frequently_nhds_iff.mpr fun _ hY _ =>
        ⟨Y,hY,hy,0,fun n => exact_power xy n⟩
  | inr ne =>
    let i := Classical.choice ne
    obtain ⟨d,B,hb,yb,back,hd,_⟩ := row_support_dimension hy sy
    let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    have eq : AtLeastOne X Y ↔ AtLeastOne X B :=
      row_plain_threshold (exact_id X) (exact_id X) yb back 1
    rw [eq]
    exact ⟨fun h => threshold_near hx hb (common_target_transfer hy yb h),
      fun h => common_target_transfer (fun j => (hb j).isQuantumState) back
        (at_least_one_to_weak hx (fun j => (hb j).isQuantumState) (hb i) h)⟩

/-- A strict block yields a common-support auxiliary even when the source is singular. -/
theorem common_target_strict_return {r a b : ℕ} {X : Fin r → Sq (Fin a)}
    {Y : Fin r → Sq (Fin b)} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (sy : SameRange Y) (h : StrictGain X Y) :
    CommonReturn X Y := by
  obtain ⟨n,m,hn,hm,g⟩ := h
  cases isEmpty_or_nonempty (Fin r) with
  | inl emp =>
    have xy := empty_target_single hy (fixed_overhead_at_least_one
      (overhead_of_equal hy (eventual_equal_of_gain hx hy hn hm g)))
    let K := fun _ : Fin r => (1 : Sq (Fin 1))
    exact ⟨Fin 1,inferInstance,inferInstance,K,fun i => isEmptyElim i,
      fun _ _ => rfl,exact_kron xy (exact_id K)⟩
  | inr ne =>
    obtain ⟨d,B,hb,yb,back,_⟩ := row_support_dimension hy sy
    have step : StrictGain X B := ⟨n,m,hn,hm,exact_trans g (exact_power yb m)⟩
    exact common_return_push (exact_id X) back (strict_common_return hx hb step)

end QuantumCommon
