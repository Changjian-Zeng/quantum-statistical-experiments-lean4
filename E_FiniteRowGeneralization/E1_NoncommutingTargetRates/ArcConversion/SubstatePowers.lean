import PeakComparison

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}

def magnify (P : Input T) {c : ℝ} (hc : 0 < c) : Input T :=
  ⟨packetOf (fun i => c • P.val.val i) (fun i => (P.val.hp i).smul hc), P.property⟩

theorem magnify_eq (P : Input T) {c : ℝ} (hc : 0 < c) :
    flat T hc * state P = state (magnify P hc) := by
  rw [flat,← state_join]
  let e := Equiv.punitProd P.val.D
  refine relabel_eq e fun i => ?_
  change (c • P.val.val i).submatrix e e = (c • (1:Sq Unit)) ⊗ₖ P.val.val i
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  simp [Matrix.smul_apply,e,Complex.real_smul]

theorem flat_cancel {a : ℝ} (ha : 0 < a) :
    flat T ha * flat T (inv_pos.mpr ha) = 1 := by
  rw [flat,flat,← scalar_mul]
  simp only [mul_inv_cancel₀ ha.ne',weight_one]

theorem flat_growth [Fintype T] {x y : System T} {a : ℝ} (ha : 0 < a)
    (h : RowCompare.cancel lower x (flat T ha * y)) :
    ∃ c : ℝ, ∃ hc : 0 < c, ∀ n : ℕ, lower (x^n)
      (flat T (mul_pos hc (pow_pos ha n)) * y^n) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨⟨p,hp,u⟩,⟨q,hq,v⟩⟩ := flat_sandwich z
  let law := lower_law T
  refine ⟨q*p⁻¹,mul_pos hq (inv_pos.mpr hp),fun n => ?_⟩
  have e := law.trans (law.mul u (x^n)) (by
    rw [mul_comm z]
    exact raised law hz n)
  have g := law.mul (law.trans e (by
    rw [mul_comm _ z]
    exact law.mul v ((flat T ha * y)^n))) (flat T (inv_pos.mpr hp))
  rw [show flat T hp * x^n * flat T (inv_pos.mpr hp) =
      flat T hp * flat T (inv_pos.mpr hp) * x^n by ac_rfl,flat_cancel hp,one_mul] at g
  rw [mul_pow,← flat_pow] at g
  rw [flat,scalar_mul T (mul_pos hq (inv_pos.mpr hp)) (pow_pos ha n),scalar_mul T hq (inv_pos.mpr hp)]
  convert g using 1
  unfold flat
  ac_rfl

end PacketSystems
