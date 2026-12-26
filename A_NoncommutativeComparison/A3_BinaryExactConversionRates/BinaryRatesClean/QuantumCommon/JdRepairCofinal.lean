import QuantumCommon.JdRepairPacket

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker
set_option maxHeartbeats 1800000

variable {I G F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F]
    {X : Fin 2 → Sq I} {R : Fin 2 → Sq F} {Y : Fin 2 → Sq G}
    {a b P M : ℕ}

/-- Repeating a packet does not require a readout on either group. -/
theorem jdRepair_repeat {m n u : ℕ}
    (h : Exact (fun i => fcBlock R m i ⊗ₖ fcBlock X n i) (fcBlock Y u)) (c : ℕ) :
    Exact (fun i => fcBlock R (c*m) i ⊗ₖ fcBlock X (c*n) i) (fcBlock Y (c*u)) := by
  let e : ((Fin c → (Fin m → F)) × (Fin c → (Fin n → I))) ≃
      (Fin c → (Fin m → F) × (Fin n → I)) :=
    ⟨fun x j => (x.1 j,x.2 j), fun w => (fun j => (w j).1,fun j => (w j).2),
      fun _ => rfl,fun _ => rfl⟩
  refine exact_trans (exact_kron (jdNest R c m).2 (jdNest X c n).2)
    (exact_trans (jdRelabel e ?_) (exact_trans (exact_power h c) (jdNest Y c u).1))
  intro i
  ext x y : 1
  simp [fcBlock,e,tensorPowerMat_apply,kroneckerMap_apply,Finset.prod_mul_distrib]

/-- To obtain the requested ratio c, repeat c times and discard P-cM of the P rays.
    The new packet has P rays and cP fresh groups. -/
theorem jdRepair_resize (hr : ∀ i, (R i).trace = 1) {c : ℕ} (hc : c*M ≤ P)
    (h : Exact (fun i => fcBlock R M i ⊗ₖ fcBlock X (P*a) i) (fcBlock Y (P*b))) :
    Exact (fun i => fcBlock R P i ⊗ₖ fcBlock X (c*P*a) i) (fcBlock Y (c*P*b)) := by
  rw [Nat.mul_assoc c P a,Nat.mul_assoc c P b]
  exact exact_trans (exact_kron (discard_power R hr hc) (exact_id _)) (jdRepair_repeat h c)

/-- No divisibility condition and no bounded gap condition on the available ratios. -/
theorem jdSupply_cofinal (hr : ∀ i, (R i).trace = 1) :
    JdSupply X R Y a b ↔
      ∀ c : ℕ, 0 < c → ∃ P M : ℕ, 0 < M ∧ c*M ≤ P ∧
        Exact (fun i => fcBlock R M i ⊗ₖ fcBlock X (P*a) i) (fcBlock Y (P*b)) := by
  constructor
  · intro h c hc
    obtain ⟨m,hm,he⟩ := h c hc
    exact ⟨c*m,m,hm,le_rfl,he⟩
  · intro h c hc
    obtain ⟨P,M,hm,hp,he⟩ := h c hc
    exact ⟨P,lt_of_lt_of_le (Nat.mul_pos hc hm) hp,jdRepair_resize hr hp he⟩

theorem jdRepair_cofinal (hx : ∀ i, IsQuantumState (X i)) (hr : ∀ i, IsQuantumState (R i))
    (h : ∀ c : ℕ, 0 < c → ∃ P M : ℕ, 0 < M ∧ c*M ≤ P ∧ JdRepairSpectrum
      (fun i => fcBlock R M i ⊗ₖ fcBlock X (P*a) i) (fcBlock Y (P*b))) :
    JdSupply X R Y a b := by
  apply (jdSupply_cofinal (fun i => (hr i).2)).mpr
  intro c hc
  obtain ⟨P,M,hm,hp,hs⟩ := h c hc
  exact ⟨P,M,hm,hp,jdPacket_iff.mp (jdRepair_packet hx hr hs)⟩

end QuantumCommon
