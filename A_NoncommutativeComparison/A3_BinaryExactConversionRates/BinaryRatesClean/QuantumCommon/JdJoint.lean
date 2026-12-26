import QuantumCommon.JdPacket
import QuantumCommon.JdGramRate
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- The ratio is chosen first. The length of the packet may depend on it. -/
def JdSupply (Z : Fin 2 → Sq I) (R : Fin 2 → Sq U) (Y : Fin 2 → Sq G)
    (a b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ M : ℕ, 0 < M ∧
    Exact (fun j => fcBlock R M j ⊗ₖ fcBlock Z (c*M*a) j) (fcBlock Y (c*M*b))

theorem jdRatio {a b : ℕ} {r : ℝ} (hr : 0 ≤ r) (hs : r*a < b) :
    ∃ c : ℕ, 0 < c ∧ ∀ M : ℕ, 0 < M →
      r * ((↑(c*M) : ℝ)+M) * a < ↑(c*M)*(b:ℝ) := by
  have he := sub_pos.mpr hs
  obtain ⟨c,hc⟩ := exists_nat_gt (r*a/(b-r*a))
  have hcp : 0 < (c:ℝ) := lt_of_le_of_lt (by positivity) hc
  refine ⟨c,Nat.cast_pos.mp hcp,fun M hm => ?_⟩
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hc)
    (Nat.cast_pos.mpr hm : (0:ℝ) < M)
  push_cast
  linarith only [h]

theorem jdSupply_rate {a b : ℕ} {r : ℝ} (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hw : ∀ i, IsQuantumState (R i))
    (hd : JdRead (fcBlock Z a) (fcBlock Y b) R)
    (hs : JdSupply Z R Y a b) (ha : 0 < a) (hr : 0 ≤ r) (hg : r*a < b) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨c,hc,h⟩ := jdRatio hr hg
  obtain ⟨M,hm,he⟩ := hs c hc
  exact jdRate hz hy hw hd (jdPacket_iff.mpr he) ha (Nat.mul_pos hc hm) hr (h M hm)

/-- The detection constant is fixed independently of all later data. -/
theorem jdJoint_detect (hx : ∀ i, IsQuantumState (Z i))
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      [Nonempty F] {B : Fin 2 → Sq D} {z : Fin 2 → F → ℂ} {n b : ℕ}
      {S : Fin 2 → Sq (Fin b → D)} {L r : ℝ},
      (∀ i, IsQuantumState (B i)) → (∀ i, star (z i) ⬝ᵥ z i = 1) → 0 ≤ L →
      (∀ i, LoewnerLE (S i) ((L : ℂ) • fcBlock B b i)) →
      JdGramInput (fcBlock Z n) S z →
      let N := n + ⌈log (1+L) / a⌉₊
      JdSupply Z (fun i => vecProj (z i)) B N b →
      0 < N → 0 ≤ r → r*N < b → EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨a,ha,h⟩ := jdRepair_detect hx h₀ h₁
  refine ⟨a,ha,?_⟩
  intro D F _ _ _ _ _ B z n b S L r hy hz hL hS hg N hs hn hr ht
  obtain ⟨c,hc,he⟩ := jdRatio hr ht
  obtain ⟨M,hm,hp⟩ := hs c hc
  exact h hy (fun i => jdGram_ray_state (hz i)) hL hS
    (jdGram_block (fcBlock_state hx n) hz hg)
    (jdPacket_iff.mpr hp) hn (Nat.mul_pos hc hm) hr (he M hm)

end QuantumCommon
