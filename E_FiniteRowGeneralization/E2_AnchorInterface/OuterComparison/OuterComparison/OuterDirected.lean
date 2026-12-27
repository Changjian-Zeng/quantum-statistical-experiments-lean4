import OuterComparison.OuterOrder

/-! Exterior comparison along an inclusion of auxiliary supports. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ}

/-- All rows under the anchor share one exterior operation. -/
theorem outer_directed_comparison (hx : ∀ i, IsQuantumState (X i)) (hz : ∀ i, IsQuantumState (Z i))
    (hp : OuterProjection (X o) P) (hq : Q.IsHermitian) (eq : Q * Q = Q)
    (he : Q * Z o * Q = 0) (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i, supportedIn (K i) (K o))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i)) :
    (∀ i, outerMass Q Z i ≤ outerMass P X i) ∧
      ∀ i j, supportedIn (K i) (K j) → ∀ c : ℝ, 0 ≤ c →
        (c • (P * X j * P) - P * X i * P).PosSemidef →
        (c • (Q * Z j * Q) - Q * Z i * Q).PosSemidef := by
  obtain ⟨T,pos,tr,e⟩ := outer_cut hx hz hk o h hs hp.1 hp.2.1 hq eq hp.2.2.2 he
  have x (i) := (outer_mass_bounds (hx i) hp.1 hp.2.1).1
  have z (i) := (outer_mass_bounds (hz i) hq eq).1
  exact ⟨fun i => outer_trace_cancel (x i) (hk i) T tr (e i),
    fun i j hij _ hc hle => outer_order_cancel (x i) (x j) (z i) (z j)
      (hk i) (hk j) hij T pos (e i) (e j) hc hle⟩

/-- Only the two specified rows and the anchor require support inclusions. -/
theorem outer_directed_pair (hx : ∀ i, IsQuantumState (X i)) (hz : ∀ i, IsQuantumState (Z i))
    (hp : OuterProjection (X o) P) (hq : Q.IsHermitian) (eq : Q * Q = Q)
    (he : Q * Z o * Q = 0) (hk : ∀ i, IsQuantumState (K i))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    {i j : τ} (hij : supportedIn (K i) (K j)) (hjo : supportedIn (K j) (K o)) :
    outerMass Q Z i ≤ outerMass P X i ∧ outerMass Q Z j ≤ outerMass P X j ∧
      ∀ c : ℝ, 0 ≤ c → (c • (P * X j * P) - P * X i * P).PosSemidef →
        (c • (Q * Z j * Q) - Q * Z i * Q).PosSemidef := by
  let D := {k : τ // supportedIn (K k) (K o)}
  let a : D := ⟨o,domain_of_le (by rw [sub_self]; exact PosSemidef.zero)⟩
  let u : D := ⟨i,domain_trans hij hjo⟩
  let v : D := ⟨j,hjo⟩
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨ht,ho⟩ := outer_directed_comparison
    (X := fun k : D => X k.val) (Z := fun k : D => Z k.val)
    (K := fun k : D => K k.val) (o := a) (fun k => hx k.val) (fun k => hz k.val)
    hp hq eq he (fun k => hk k.val) (fun k => k.property) ⟨Φ,fun k => hΦ k.val⟩
  exact ⟨ht u,ht v,ho u v hij⟩

end QuantumCommon
