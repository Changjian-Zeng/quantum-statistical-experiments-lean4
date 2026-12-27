import TangentScale

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L I : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {D : Packet L → ℝ} {b : L} {X Y : L → Sq I}

variable {q t m z : ℝ}

theorem Tangent.fill (r : Tangent b D) (g : Gains b D q)
    [Nonempty I] (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (u : (Y b).trace = 1) {P : Sq I} (hp : P.PosDef) (a : X b + P = Y b)
    (ht : 0 ≤ t) (x : ∀ i, i ≠ b → X i ≤ exp t • Y i)
    (p : ∀ i, P ≤ exp m • Y i) :
    D (packetOf Y hy) ≤ D (packetOf X hx) + (t+1) * q + P.trace.re * m * q := by
  let Z : L → Sq I := fun _ => P
  have hz : ∀ i, (Z i).PosDef := fun _ => hp
  let B := fun i => margin b (-m) i • Z i
  let C := fun i => X i + B i
  have hb : ∀ i, (B i).PosDef := fun i => (hz i).smul (margin_pos b (-m) i)
  have hc : ∀ i, (C i).PosDef := fun i => (hx i).add (hb i)
  have v := r.mono _ _ (fold_step hx hb hc (fun _ => rfl))
  rw [r.add] at v
  have h := r.background hc (fun i => (hy i).smul (margin_pos b (t+1) i))
    (by simpa [C,B,Z,margin] using a) (fun i hi => by
      have e := smul_le_smul_of_nonneg_left (p i) (exp_pos (-m)).le
      rw [smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul] at e
      have h : exp t + 1 ≤ exp (t+1) := by
        rw [exp_add]
        nlinarith [one_le_exp_iff.mpr ht,add_one_le_exp (1:ℝ)]
      simp only [C,B,Z,margin,ite_eq_right hi]
      refine (add_le_add (x i hi) e).trans ?_
      rw [show exp t • Y i + Y i = (exp t + 1) • Y i by rw [add_smul,one_smul]]
      exact smul_le_smul_of_nonneg_right h (hy i).posSemidef.nonneg)
  have l := h.trans v
  have e : D (packetOf Z hz) = 0 := r.fixed hp
  rw [r.margin_value g hy,r.margin_value g hz,e,u,Complex.one_re] at l
  change _ ≤ _ + (0 - -m * P.trace.re * q) at l
  linarith

theorem Tangent.block (r : Tangent b D) (g : Gains b D q) (hq : 0 ≤ q)
    [Nonempty I] (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (u : (Y b).trace = 1) {P : Sq I} (hp : P.PosDef) (a : X b + P = Y b)
    (ht : 0 ≤ t) (x : ∀ i, i ≠ b → X i ≤ exp t • Y i)
    (p : ∀ i, P ≤ exp m • Y i) {F : L → Sq Unit} (hf : ∀ i, (F i).PosDef) (hz : 0 < z)
    (e : F b = z • (1:Sq Unit)) (v : ∀ i, i ≠ b → F i ≤ 1)
    (W : Packet L) (comp : Exact W.val (fun i => fromBlocks (X i) 0 0 (F i))) :
    D (packetOf Y hy) ≤ D W + (t+2) * q + P.trace.re * m * q := by
  have l := r.fill g hx hy u hp a ht x p
  have k := r.flag g hq hf hz e v
  have f := r.mono W ((packetOf X hx).sum (packetOf F hf)) comp
  rw [r.add] at f
  linarith

end OrderFamily
