import QuantumCommon.JdDelivery
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I] {A V W : Sq I} {c d : ℝ}

def JdWeight (A V : Sq I) (c : ℝ) : Prop := V * A * Vᴴ ≤ c • A

theorem jdWeight_mono (ha : 0 ≤ A) (hv : JdWeight A V c) (h : c ≤ d) :
    JdWeight A V d :=
  le_trans hv (smul_le_smul_of_nonneg_right h ha)

theorem jdWeight_mul (hv : JdWeight A V c) (hw : JdWeight A W d) (hd : 0 ≤ d) :
    JdWeight A (V*W) (d*c) := by
  have he : 0 ≤ V * (d • A - W*A*Wᴴ) * Vᴴ :=
    ((sub_nonneg.mpr hw).posSemidef.mul_mul_conjTranspose_same V).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at he
  unfold JdWeight
  rw [conjTranspose_mul,mul_smul]
  have hh := le_trans (sub_nonneg.mp he) (smul_le_smul_of_nonneg_left hv hd)
  simpa only [Matrix.mul_assoc] using hh

theorem jdWeight_three (ha : 0 ≤ A) (hv : JdWeight A V c) (hc : 1 ≤ c) :
    JdWeight A (V+V-1) (9*c) := by
  have hm : V*A*Vᴴ ≤ c • A := hv
  have hn : A ≤ c • A := by simpa using smul_le_smul_of_nonneg_right hc ha
  have ht := (ha.posSemidef.mul_mul_conjTranspose_same (V+1)).nonneg
  have he : (V+V-1)*A*(V+V-1)ᴴ + ((V+1)*A*(V+1)ᴴ+(V+1)*A*(V+1)ᴴ) =
      (V*A*Vᴴ + V*A*Vᴴ + A) + (V*A*Vᴴ + V*A*Vᴴ + A) + (V*A*Vᴴ + V*A*Vᴴ + A) := by
    rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one,conjTranspose_add,conjTranspose_one]
    noncomm_ring
  have hx := add_le_add (add_le_add hm hm) hn
  refine le_trans (le_add_of_nonneg_right (add_nonneg ht ht)) ?_
  rw [he]
  refine le_trans (add_le_add (add_le_add hx hx) hx) ?_
  simp only [← add_smul]
  exact le_of_eq (by congr 1; ring)

end QuantumCommon
