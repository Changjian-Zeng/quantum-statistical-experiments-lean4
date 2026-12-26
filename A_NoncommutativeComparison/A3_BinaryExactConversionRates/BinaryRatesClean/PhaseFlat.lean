import ReadBounds

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid SphereCalculus
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L]

theorem read_flat (k : PhaseLabel L) (W : Packet L) {A : Sq W.D} (h : ∀ l, W.val l = A) :
    readOp k W = A := by
  let l := k.pick 0
  refine Eq.trans ?_ ((read_pure W l).trans (h l))
  apply inverse_unique (read_pos k W) (read_pos (pureLabel l) W)
  intro x
  have energy (P : W.D → Polynomial ℂ) :
      labelEnergy W 0 k.pick P = labelEnergy W 0 (pureLabel l).pick P := by
    simp only [labelEnergy, labelForm, h, Pi.zero_apply]
  rw [read_value, read_value, low, low]
  simp_rw [energy]

theorem read_one (k : PhaseLabel L) (W : Packet L) (h : ∀ l, W.val l = 1) :
    readOp k W = 1 :=
  read_flat k W h

end CircleRead

#print axioms CircleRead.read_flat
#print axioms CircleRead.read_one
