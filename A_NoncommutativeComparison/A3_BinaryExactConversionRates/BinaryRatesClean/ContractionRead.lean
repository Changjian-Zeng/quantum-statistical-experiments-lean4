import BranchFull
import ResidualLimit
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 320000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

variable [DecidableEq L] {b : L} {X Y : L → Sq D} {K W : Sq D}

theorem first_bound (hw : OpenPowers w) (hs : ∀ i, i ≠ b → 0 < w i)
    (hx : ∀ i, (X i).PosDef) (h : Kᴴ*K + Wᴴ*W = 1)
    (hc : ∀ i, i ≠ b → (Y i*K)ᴴ*(Y i*K) ≤ (X i)ᴴ*X i)
    {u : ℝ} (hu : 0 < u) (i : L) : ∃ z : ℝ, 0 < z ∧
      (i ≠ b → Full (contractChannel K W h) (X i)
        (fromBlocks (exp (-w i*u/2) • Y i) 0 0 (z • (1:Sq D))) (w i) 0) := by
  by_cases e : i = b
  · exact ⟨1,one_pos,fun ne => (ne e).elim⟩
  obtain ⟨z,hz,p⟩ := branch_pos h (hx i) (hc i e) (hs i e) (hw i).2.1 hu
  exact ⟨z,hz,fun _ => p⟩

theorem two_bounds (hb : w b < 0)
    (h : Kᴴ*K + Wᴴ*W = 1)
    (hn : (X b)ᴴ*X b ≤ (Y b*K)ᴴ*(Y b*K))
    (u : ℝ) (z : L → ℝ)
    (cmp : ∀ i, i ≠ b → Full (contractChannel K W h) (X i)
        (fromBlocks (exp (-w i*u/2) • Y i) 0 0 (z i • (1:Sq D))) (w i) 0)
    (t : ℝ) (i : L) : Full (contractChannel K W h) (X i) (fromBlocks
    (exp (-w i*onOthers b u i/2) • Y i) 0 0
    (exp (-w i*((Pi.single b t : L → ℝ) i)/2) • (z i • (1:Sq D)))) (w i) 0 := by
  by_cases e : i = b
  · subst i
    rw [onOthers,ite_eq_left (rfl : b = b),mul_zero,zero_div,exp_zero,one_smul]
    exact branch_neg h hn hb _
  · rw [onOthers,ite_eq_right e,Pi.single_eq_of_ne e,mul_zero,zero_div,exp_zero,one_smul]
    exact cmp i e

variable [Fintype L]

theorem contraction_read (hw : OpenPowers w) (r : Reading w f)
    (hb : w b < 0) (hp : 0 < coeff w f b) (hs : ∀ i, i ≠ b → 0 < w i)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hk : Kᴴ*K ≤ 1)
    (hn : (X b)ᴴ*X b ≤ (Y b*K)ᴴ*(Y b*K))
    (hc : ∀ i, i ≠ b → (Y i*K)ᴴ*(Y i*K) ≤ (X i)ᴴ*X i) :
    f (packetOf X hx) ≤ f (packetOf Y hy) := by
  obtain ⟨W,h⟩ := contract_rest hk
  refine shrink_shift hw r b (X:=packetOf X hx) (Y:=packetOf Y hy) ?_
  intro u hu
  choose z hz cmp using first_bound hw hs hx h hc hu
  let Z : Packet L := packetOf (fun i => z i • (1:Sq D)) (fun i => Matrix.PosDef.one.smul (hz i))
  refine remove_residual hw r hp (Z:=Z) (X:=packetOf X hx)
    (Y:=shiftBy w (onOthers b u) (packetOf Y hy)) ?_
  intro t
  exact ⟨contractChannel K W h,two_bounds hb h hn u z cmp t⟩

end CongruentForms
#print axioms CongruentForms.first_bound
#print axioms CongruentForms.two_bounds
#print axioms CongruentForms.contraction_read
