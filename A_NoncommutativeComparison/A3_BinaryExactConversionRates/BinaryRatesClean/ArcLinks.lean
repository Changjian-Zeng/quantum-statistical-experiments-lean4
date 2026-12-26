import ArcPush

noncomputable section
namespace ArcOrder
open Matrix JointGrid CircleRead CircleLimits SphereCalculus TraceStates PeakForms ExteriorPowers QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem compatible_comm (m : Compatible M) {X : Packet L} {H : Sq X.D}
    (t : Links X X H) : M X * H = H * M X := by
  refine link_span t (fun A => M X * A = A * M X) ?_ ?_ ?_ ?_
  · simp
  · intro A B a b
    rw [Matrix.mul_add, Matrix.add_mul, a, b]
  · intro z A a
    rw [Matrix.mul_smul, Matrix.smul_mul, a]
  intro A a b c
  obtain ⟨Y,U,u,v,l⟩ := projection_frame a b c
  have f := compatible_frame m l u
  have g := congrArg Matrix.conjTranspose f
  rw [conjTranspose_mul, conjTranspose_mul, (m.pos X).1.eq, (m.pos Y).1.eq] at g
  rw [← v, ← Matrix.mul_assoc, ← f, Matrix.mul_assoc, g, Matrix.mul_assoc]

theorem compatible_link (m : Compatible M) {X Y : Packet L} {R : Matrix X.D Y.D ℂ}
    (h : Links X Y R) : M X * R = R * M Y := by
  let H : Sq (X.D ⊕ Y.D) := fromBlocks 0 R 0 0
  have t : Links (X.sum Y) (X.sum Y) H := by
    intro l
    change H * fromBlocks (X.val l) 0 0 (Y.val l) =
      fromBlocks (X.val l) 0 0 (Y.val l) * H
    simp [H, fromBlocks_multiply, h l]
  have b := compatible_comm m t
  rw [m.add] at b
  change fromBlocks (M X) 0 0 (M Y) * H = H * fromBlocks (M X) 0 0 (M Y) at b
  simp only [H, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at b
  ext i j : 1
  exact congrArg (fun A : Sq (X.D ⊕ Y.D) => A (Sum.inl i) (Sum.inr j)) b

variable [Fintype L] (i : PhaseLabel L) (X Y : Packet L) (R : Matrix X.D Y.D ℂ)

theorem read_link (h : ∀ l, X.val l * R = R * Y.val l) :
    readOp i X * R = R * readOp i Y :=
  compatible_link (compatible_read i) (X := X) (Y := Y) (fun l => (h l).symm)

theorem read_weighted (z : L → ℝ)
    (h : ∀ l, X.val l * R = Real.exp (z l) • (R * Y.val l)) :
    readOp i X * R = Real.exp (CircleLimits.slope (freq i) z) • (R * readOp i Y) := by
  have e : ∀ l, (Real.exp (-z l) • X.val l) * R = R * Y.val l := by
    intro l
    rw [Matrix.smul_mul, h, Real.exp_neg, inv_smul_smul₀ (Real.exp_pos _).ne']
  have f := read_link i (tiltPacket X z) Y R e
  rw [phase_tilt] at f
  change (Real.exp (-CircleLimits.slope (freq i) z) • readOp i X) * R = R * readOp i Y at f
  rw [Matrix.smul_mul, Real.exp_neg] at f
  rw [← f, smul_inv_smul₀ (Real.exp_pos _).ne']

end ArcOrder
#print axioms ArcOrder.compatible_comm
#print axioms ArcOrder.compatible_link
#print axioms ArcOrder.read_link
#print axioms ArcOrder.read_weighted
