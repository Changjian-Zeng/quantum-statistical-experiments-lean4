import InteriorTarget
import AuxiliaryChoice
import CommonWitness

/-! Trace neighborhoods with no distinguished row. The additional input
length in a preparation may depend on the approximating target. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {σ : Sq J} {P Q : (ι → Sq J) → Prop}

def FreeNear (_X : ι → Sq I) (Y : ι → Sq J) (P : (ι → Sq J) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Z, ((∀ i, IsQuantumState (Z i)) ∧ P Z) ∧
    ∀ i, halfTrace (Z i - Y i) < ε

omit [Fintype I] [DecidableEq I] in
theorem FreeNear.mono (hp : FreeNear X Y P)
    (f : ∀ Z, (∀ i, IsQuantumState (Z i)) → P Z → Q Z) : FreeNear X Y Q := by
  intro ε hε
  obtain ⟨Z,⟨hz,p⟩,h⟩ := hp ε hε
  exact ⟨Z,⟨hz,f Z hz p⟩,h⟩

theorem prepared_overhead (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : PreparedReturn X Y) : FixedOverhead X Y := by
  obtain ⟨G,f,d,K,hk,hp,r⟩ := h
  obtain ⟨c,_,g⟩ := prepared_return_blocks hx hy hk hp r
  exact ⟨c,g⟩

theorem covered_overhead [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : CoveredReturn X Y) : FixedOverhead X Y :=
  prepared_overhead hx hy ((covered_return_iff_prepared_return hx hy).mp h)

theorem fixed_overhead_at_least_one (h : FixedOverhead X Y) : AtLeastOne X Y := by
  obtain ⟨c,v⟩ := h
  apply corrected_threshold (c := 0)
  exact fun k => ⟨c,fun t => by simpa only [Nat.mul_zero,Nat.add_zero] using v (t*k)⟩

variable [Fintype ι]

omit [Fintype I] [DecidableEq I] in
theorem free_near_iff_frequently (X : ι → Sq I) (Y : ι → Sq J) (P : (ι → Sq J) → Prop) :
    FreeNear X Y P ↔ ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ P Z :=
  (trace_neighborhood Y (fun Z => (∀ i, IsQuantumState (Z i)) ∧ P Z)).symm

theorem free_near_to_weak (_hx : ∀ i, IsQuantumState (X i))
    (f : ∀ Z, (∀ i, IsQuantumState (Z i)) → P Z → FixedOverhead X Z)
    (hp : FreeNear X Y P) : WeakApprox X Y :=
  (free_near_iff_frequently X Y _).mp (hp.mono f)

/-- A threshold target need not itself admit a block with equal lengths.
Each strictly positive reset produces a strict gain. -/
theorem at_least_one_to_weak (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hσ : IsFaithfulState σ)
    (h : AtLeastOne X Y) : WeakApprox X Y := by
  apply (weak_approx_iff_mix hx hy hσ).mpr
  intro b hb
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    obtain ⟨Φ,_⟩ := constant_state_channel (Fin 1 → I) _
      (tensorPowerMat_isQuantumState hσ.isQuantumState 2)
    exact ⟨1,2,one_pos,by decide,Φ,fun i => isEmptyElim i⟩
  | inr inhabited =>
    let _ : Nonempty J := by
      by_contra e
      let _ : IsEmpty J := not_nonempty_iff.mp e
      have z : σ = 0 := by ext i; exact isEmptyElim i
      exact zero_ne_one (by simpa only [z,trace_zero] using hσ.2 : (0:ℂ) = 1)
    obtain ⟨n,hn,g⟩ := faithful_mixture_growth hy hσ hb
    exact gain_compose hx hy (fun i => (mixedRows_faithful hy hσ hb i).isQuantumState)
      h ⟨n,n+1,hn,Nat.lt_succ_self _,g⟩

/-- A second approximation can be made inside the original neighborhood. -/
theorem free_near_at_least_one_to_weak (hx : ∀ i, IsQuantumState (X i))
    (hσ : IsFaithfulState σ) (hp : FreeNear X Y (AtLeastOne X)) : WeakApprox X Y := by
  apply frequently_frequently_nhds.mp
  apply ((free_near_iff_frequently X Y _).mp hp).mono
  exact fun _ h => at_least_one_to_weak hx h.1 hσ h.2

theorem weak_to_free_near_at_least_one (h : WeakApprox X Y) : FreeNear X Y (AtLeastOne X) :=
  (free_near_iff_frequently X Y _).mpr (h.mono fun _ v =>
    ⟨v.1,fixed_overhead_at_least_one v.2⟩)

theorem free_near_at_least_one_iff_weak (hx : ∀ i, IsQuantumState (X i))
    (hσ : IsFaithfulState σ) : FreeNear X Y (AtLeastOne X) ↔ WeakApprox X Y :=
  ⟨free_near_at_least_one_to_weak hx hσ,weak_to_free_near_at_least_one⟩

end QuantumCommon
