import OrdinaryDiagonal

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real JointGrid CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem ordinary_one (r : Ordinary c g) : g (Packet.one L) = 1 := by
  have h : g (Packet.one L) = g (scalarInput (fun _ => 0)) := by
    apply ordinary_move r (Equiv.refl Unit)
    intro i
    change Real.exp 0 • (1:Sq Unit) = 1
    rw [exp_zero,one_smul]
  rw [h,r.scalar]
  simp

theorem ordinary_empty_packet (r : Ordinary c g) (Y : Packet L) [IsEmpty Y.D] : g Y = 0 :=
  ordinary_empty r Y

theorem ordinary_power (r : Ordinary c g) (Y : Packet L) (n : ℕ) :
    g (Y.tensor n) = (g Y)^n := by
  induction n with
  | zero =>
    let e := Equiv.ofUnique (Fin 0 → Y.D) Unit
    have h : g (Y.tensor 0) = g (Packet.one L) := by
      apply ordinary_move r e
      intro i
      change (1:Sq Unit).submatrix e e = tensorPowerMat (Y.val i) 0
      rw [submatrix_one_equiv,tensor_zero]
    rw [h,ordinary_one r,pow_zero]
  | succ n ih =>
    have h : g (Y.tensor (n+1)) = g (Y.prod (Y.tensor n)) :=
      ordinary_move r (splitFirst Y.D n) (fun i => (split_tensor (Y.val i) n).symm)
    rw [h,r.mul,ih,pow_succ']

end SingleSign

#print axioms SingleSign.ordinary_one
#print axioms SingleSign.ordinary_empty_packet
#print axioms SingleSign.ordinary_power
