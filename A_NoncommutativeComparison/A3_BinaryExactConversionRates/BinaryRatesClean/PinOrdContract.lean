import PinOrdLog
import GramChange

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {D L : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable {K W X Y : Sq D}

theorem anchor_branch (h : Kᴴ*K + Wᴴ*W = 1)
    (hx : X.PosDef) (hy : Y.PosDef) (hc : K * associated X * Kᴴ ≤ associated Y)
    {u : ℝ} (hu : 0 < u) : ∃ z : ℝ, 0 < z ∧
      Step (contractChannel K W h) X
        (fromBlocks (exp (-1*u/2) • Y) 0 0 (z • (1:Sq D))) 1 := by
  obtain ⟨q,hq⟩ := RayForms.trace_bound (associated_pos hx) Matrix.PosDef.one W
  let v := ((1:Sq D)⁻¹ * (W * associated X * Wᴴ)).trace.re
  let t := log (v+1)
  have up : 0 < v + 1 := add_pos_of_nonneg_of_pos q zero_lt_one
  refine ⟨exp (-1*t/2),exp_pos _,fun _ => ?_,fun a => (lt_irrefl _ a).elim⟩
  have left : K * associated X * Kᴴ ≤ exp u • associated Y := hc.trans
    (le_smul_of_one_le_left (associated_pos hy).posSemidef.nonneg (one_le_exp hu.le))
  have right : W * associated X * Wᴴ ≤ exp t • (1:Sq D) := by
    rw [show exp t = v+1 from exp_log up]
    exact hq.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      Matrix.PosDef.one.posSemidef.nonneg)
  have d := blk_posSemidef (Matrix.le_iff.mp left) (Matrix.le_iff.mp right)
  rw [← blk_sub,← Matrix.le_iff] at d
  change (contractChannel K W h).apply (associated X) ≤ associated (blk _ _)
  rw [contract_apply,associated_sum (hy.smul (exp_pos _)) (Matrix.PosDef.one.smul (exp_pos _)),
    associated_scale hy,associated_line]
  exact d

theorem pos_branch (h : Kᴴ*K + Wᴴ*W = 1) {s : ℝ}
    (hx : X.PosDef) (hy : Y.PosDef) (hs : 0 < s) (ht : s ≤ 1)
    (hc : (Y*K)ᴴ*(Y*K) ≤ Xᴴ*X) (ha : s = 1 → K * associated X * Kᴴ ≤ associated Y)
    {u : ℝ} (hu : 0 < u) : ∃ z : ℝ, 0 < z ∧
      Step (contractChannel K W h) X
        (fromBlocks (exp (-s*u/2) • Y) 0 0 (z • (1:Sq D))) s := by
  rcases ht.eq_or_lt with e|e
  · subst s
    exact anchor_branch h hx hy (ha rfl) hu
  obtain ⟨z,hz,hf⟩ := branch_pos h hx hc hs e hu
  exact ⟨z,hz,fun d => (e.ne d).elim,fun _ => hf⟩

variable [Fintype L] [DecidableEq L] {b : L}

theorem remove_tail (r : ClosedReading w f)
    (hb : 0 < coeff w f b) {X Y Z : Packet L}
    (h : ∀ t : ℝ, Through w X (Y.sum (shiftBy w (Pi.single b t) Z))) :
    f X ≤ f Y := by
  have lim := (exp_vanish 0 hb).mul_const (f Z)
  have a := (tendsto_const_nhds (x := f Y)).add lim
  rw [zero_mul,add_zero] at a
  apply ge_of_tendsto a
  apply Eventually.of_forall
  intro t
  have e := r.mono (X:=X) (Y:=Y.sum (shiftBy w (Pi.single b t) Z)) (h t)
  rw [r.add,r.scale, axis_formula r, ← axis_expansion r,
    axis_single] at e
  simpa only [zero_add] using e

theorem shrink_other (r : ClosedReading w f) (b : L) {X Y : Packet L}
    (h : ∀ u : ℝ, 0 < u → f X ≤ f (shiftBy w (onOthers b u) Y)) :
    f X ≤ f Y := by
  let S := ∑ i, onOthers b 1 i * coeff w f i
  have e (u : ℝ) : f (shiftBy w (onOthers b u) Y) = exp (u*S) * f Y := by
    rw [r.scale,axis_formula r]
    suffices q : ∑ i, onOthers b u i * coeff w f i = u*S by rw [q]
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases a : i = b <;> simp [onOthers,a]
  have a : Tendsto (fun u : ℝ => exp (u*S) * f Y) (𝓝[>] 0) (𝓝 (exp (0*S) * f Y)) :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      continuous_const).continuousWithinAt
  rw [zero_mul,exp_zero,one_mul] at a
  apply ge_of_tendsto a
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← e]
  exact h u hu

theorem contract_axis (hw : ClosedPowers w) (r : ClosedReading w f)
    (hb : w b < 0) (hp : 0 < coeff w f b) (hs : ∀ i, i ≠ b → 0 < w i)
    {A B : L → Sq D}
    (hx : ∀ i, (A i).PosDef) (hy : ∀ i, (B i).PosDef)
    (hk : Kᴴ*K ≤ 1)
    (hn : (A b)ᴴ*A b ≤ (B b*K)ᴴ*(B b*K))
    (hc : ∀ i, i ≠ b → (B i*K)ᴴ*(B i*K) ≤ (A i)ᴴ*A i)
    (ha : ∀ i, w i = 1 → K * associated (A i) * Kᴴ ≤ associated (B i)) :
    f (packetOf A hx) ≤ f (packetOf B hy) := by
  obtain ⟨W,h⟩ := contract_rest hk
  refine shrink_other r b (X:=packetOf A hx) (Y:=packetOf B hy) ?_
  intro u hu
  have pos (i : L) : ∃ z : ℝ, 0 < z ∧
      (i ≠ b → Step (contractChannel K W h) (A i)
        (fromBlocks (exp (-w i*u/2) • B i) 0 0 (z • (1:Sq D))) (w i)) := by
    by_cases e : i = b
    · exact ⟨1,one_pos,fun ne => (ne e).elim⟩
    obtain ⟨z,hz,p⟩ := pos_branch h (hx i) (hy i) (hs i e) (hw i).2.1 (hc i e) (ha i) hu
    exact ⟨z,hz,fun _ => p⟩
  choose z hz cmp using pos
  let Z : Packet L := packetOf (fun i => z i • (1:Sq D)) (fun i => Matrix.PosDef.one.smul (hz i))
  refine remove_tail r hp (Z:=Z) (X:=packetOf A hx)
    (Y:=shiftBy w (onOthers b u) (packetOf B hy)) ?_
  intro t
  refine ⟨contractChannel K W h,fun i => ?_⟩
  change Step (contractChannel K W h) (A i) (fromBlocks
    (exp (-w i*onOthers b u i/2) • B i) 0 0
    (exp (-w i*((Pi.single b t : L → ℝ) i)/2) • (z i • (1:Sq D)))) (w i)
  by_cases e : i = b
  · subst i
    rw [onOthers,ite_eq_left (rfl : b = b),mul_zero,zero_div,exp_zero,one_smul]
    exact ⟨fun eq => ((hb.trans zero_lt_one).ne eq).elim,fun _ => branch_neg h hn hb _⟩
  · rw [onOthers,ite_eq_right e,Pi.single_eq_of_ne e,mul_zero,zero_div,exp_zero,one_smul]
    exact cmp i e

end PinOrd
#print axioms PinOrd.anchor_branch
#print axioms PinOrd.pos_branch
#print axioms PinOrd.remove_tail
#print axioms PinOrd.shrink_other
#print axioms PinOrd.contract_axis
