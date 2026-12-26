import WordLeft
import WordCut
import ChartPower
import CutPower
import WeightFactor
import ScaledPower

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge ConsumerResolvent WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 5500000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {Z : Fin 2 → Sq I} {n : ℕ} {P : Matrix (Fin n → I) D ℂ}

theorem word_action (hz : ∀ i, IsQuantumState (Z i)) (n : ℕ) (i : Fin 2)
    (s : ℝ) (l : Fin n → I) :
    let x := wordBasis I n
    basisK x l * atAnglePower (WordFixed.compressed Z n i) (-2*s) =
      (massPower (center_mass x) s * atAnglePower (fcBlock Z n i) (-2*s)) * basisK x l := by
  let x := wordBasis I n
  let R := basisK x l
  let Y := fcBlock Z n i
  let X := WordFixed.compressed Z n i
  have hy : Y.PosSemidef := (fcBlock_state hz n i).1
  have hx : X.PosSemidef := ((word_exact Z n).2.2 hz i).1
  have hp := center_pos (word_one I n)
  obtain ⟨J,fj,m,S,k⟩ := atAngle_spectrum hp.posSemidef
  have h := mass_complete hp k
  have comm := WordFixed.mass_commute hp k (word_comm (arcOrbit_tensor (Z i) n))
  have act (j : J) : Y * (S j * R) = (m j:ℂ) • (S j * R * X) :=
    splitCol_intertwine k comm (word_intertwine Z n i) (j,l)
  have eq (j : J) : S j * (R * atAnglePower X (-2*s)) =
      (m j ^ s : ℝ) • (S j * (atAnglePower Y (-2*s) * R)) := by
    have e := scaled_power hy hy (m := 1) one_pos (V := S j) (by
      rw [Complex.ofReal_one,one_smul]
      exact comm j) s
    rw [Real.one_rpow,one_smul] at e
    rw [← Matrix.mul_assoc,scaled_power hy hx (k.pos j) (act j) s,
      ← Matrix.mul_assoc,← e,Matrix.mul_assoc]
  have pp : ProjectionFamily S := ⟨k.herm,k.idem,k.orth,h⟩
  have ex : binEval S m = center_mass x := by
    simpa only [binEval,Complex.coe_smul] using k.expand
  have ev := mass_power pp k.pos s
  rw [ex] at ev
  change R * atAnglePower X (-2*s) = massPower (center_mass x) s * atAnglePower Y (-2*s) * R
  rw [ev,Matrix.mul_assoc,binEval,Matrix.sum_mul]
  simpa only [Matrix.smul_mul,← Matrix.sum_mul,h,Matrix.one_mul] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq j)

theorem word_weight (hz : ∀ i, IsQuantumState (Z i))
    (u : Charts Z) (w : Charts (WordFixed.compressed Z n))
    (hp : Pᴴ*P = 1) (he : P*Pᴴ = tensorPowerMat (u.H*u.Hᴴ) n)
    (i : Fin 2) (s : ℝ) {T : Sq D} (mem : P*T*Pᴴ ∈ arcOrbit I n)
    (sq : Tᴴ*T = Pᴴ * atAnglePower (fcBlock Z n i) (-2*s) * P) :
    let W := cutColumn (basisK (wordBasis I n)) P w.H
    ∀ l, W l * w.form i s = weightedForm (colMass W) s T * W l := by
  let x := wordBasis I n
  have e (l) : basisK x l * w.H * w.Hᴴ = P * Pᴴ * basisK x l := by
    rw [he, Matrix.mul_assoc _ w.H]
    exact (word_common hz u w l).symm
  have pd : (∑ l, basisK x l * (basisK x l)ᴴ).PosDef := by
    rw [basis_sum]
    exact center_pos (word_one I n)
  have m := mass_cut hp e pd s
  rw [basis_sum] at m
  have lft := (cut_data (fcBlock_state hz n) w.hi (word_cut hz u w hp he)).2.2.2
  have ⟨a,b⟩ := word_left_chart hz u w hp he mem
  intro W l
  have z := cut_intertwine hp w.hi e (word_action hz n i s) l
  rw [w.form_restore ((word_exact Z n).2.2 hz),weight_factor lft a b,sq]
  unfold center_mass at z
  rw [← Matrix.mul_assoc Pᴴ (massPower _ s),m] at z
  simpa only [Matrix.mul_assoc,W,x] using z

end WordFixed
#print axioms WordFixed.word_action
#print axioms WordFixed.word_weight
