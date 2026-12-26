import QuantumCommon.JdRepairScale
import QuantumCommon.JdJoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {I G F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F]
    {X : Fin 2 → Sq I} {R : Fin 2 → Sq F} {Y : Fin 2 → Sq G}
    {a b P M : ℕ}

/-- A prescribed common preprocessor, spectrum, target and restorer for a packet.
    The preprocessor acts on all the failure rays and all the untouched source copies. -/
def JdRepairSpectrum (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) : Prop :=
  ∃ (D O : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Fintype O) (_ : DecidableEq O)
    (_ : Nonempty O) (δ : Fin 2 → Type) (_ : ∀ i, Fintype (δ i)) (_ : ∀ i, DecidableEq (δ i))
    (A : Matrix D (Σ i, δ i) ℂ) (p : (i : Fin 2) → δ i → ℂ)
    (T : Fin 2 → Sq O) (U : Fin 2 → δ 0 × δ 1 → O → ℂ) (w : δ 0 × δ 1 → ℝ),
    Exact Z (fun i => columns A i * diagonal (p i) * (columns A i)ᴴ) ∧
    (∀ i, (columns A i)ᴴ * columns A i = 1) ∧ (∀ i x, 0 ≤ p i x) ∧
    (∀ i, IsQuantumState (T i)) ∧ Exact T B ∧
    (∀ e, 0 ≤ w e) ∧ (∑ e, w e ≤ 1) ∧
    (∀ e, ‖(Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩‖ ≤ w e * ‖star (U 0 e) ⬝ᵥ U 1 e‖) ∧
    (∀ i e, star (U i e) ⬝ᵥ U i e ≤ 1) ∧
    ∀ i e, p i (jdRepairEnd δ i e) • vecProj (U i e) ≤ T i

theorem jdRepair_spectrum (hx : ∀ i, (X i).trace = 1) (h : JdRepairSpectrum X Y) :
    Exact X Y := by
  obtain ⟨D,O,_,_,_,_,_,δ,_,_,A,p,T,U,w,hpre,ha,hp,ht,hpost,hn,hs,hc,hb,hz⟩ := h
  refine exact_trans hpre (exact_trans (jdRepair_weighted A p T U ha hp ?_ ht w hn hs hc hb hz) hpost)
  obtain ⟨V,hV⟩ := hpre
  intro i
  exact (congrArg Matrix.trace (hV i).symm).trans ((V.apply_trace _).trans (hx i))

theorem jdRepair_packet (hx : ∀ i, IsQuantumState (X i)) (hr : ∀ i, IsQuantumState (R i))
    (h : JdRepairSpectrum (fun i => fcBlock R M i ⊗ₖ fcBlock X (P*a) i) (fcBlock Y (P*b))) :
    JdGoal (fcBlock X a) R (fcBlock Y b) P M P := by
  apply jdPacket_iff.mpr
  apply jdRepair_spectrum _ h
  intro i
  rw [trace_kronecker,(fcBlock_state hr M i).2,(fcBlock_state hx _ i).2,one_mul]

theorem jdRepair_supply (hx : ∀ i, IsQuantumState (X i)) (hr : ∀ i, IsQuantumState (R i))
    (h : ∀ c : ℕ, 0 < c → ∃ m : ℕ, 0 < m ∧ JdRepairSpectrum
      (fun i => fcBlock R m i ⊗ₖ fcBlock X (c*m*a) i) (fcBlock Y (c*m*b))) :
    JdSupply X R Y a b := by
  intro c hc
  obtain ⟨m,hm,hs⟩ := h c hc
  exact ⟨m,hm,jdPacket_iff.mp (jdRepair_packet hx hr hs)⟩

end QuantumCommon
