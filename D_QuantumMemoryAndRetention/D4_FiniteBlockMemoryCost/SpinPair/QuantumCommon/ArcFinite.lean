import QuantumCommon.ArcGap
import QuantumCommon.SourceFits

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


def arcAdjusted (p t : ℝ) (n k : ℕ) : ℝ := (t-(spinEnergy p n k-sourceBase p n k))/n

theorem arc_adjusted (p t : ℝ) {n k : ℕ} (hn : 0 < n) (hk : 2*k ≤ n) :
    arcCut p ((k:ℝ)/n) (arcAdjusted p t n k) =
      (t-spinEnergy p n k)/spinSlope p/((n-2*k:ℕ):ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold arcCut arcAdjusted sourceBase
  rw [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (t-(spinEnergy p n k-n*spinDiv (k/n) p))/n-spinDiv (k/n) p =
      (t-spinEnergy p n k)/n by field_simp; ring]
  rw [show (1:ℝ)-2*(k/n)=((n:ℝ)-2*k)/n by field_simp]
  rw [div_mul_eq_mul_div,div_div_div_cancel_right₀ hn',mul_comm _ (spinSlope p),div_mul_eq_div_div]

theorem arc_adjusted_tube {n : ℕ} (k : Fin (n/2+1)) {L t d δ : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hn : 0 < n) (hδ : 0 < δ)
    (hl : δ ≤ (k.val:ℝ)/n) (hr : (k.val:ℝ)/n ≤ 1/2-δ)
    (ho : 4*sourceOffset δ ≤ n*d)
    (ht : (n:ℝ)*d ≤ n*L-t) (ht' : (n:ℝ)*L-t ≤ 2*(n*d)) :
    d/4 ≤ L-arcAdjusted p t n k.val ∧ L-arcAdjusted p t n k.val ≤ 4*d := by
  have h := abs_le.mp (source_energy_offset k hp hp' hn hδ hl hr)
  have hn' : (0:ℝ) < n := by positivity
  unfold arcAdjusted
  constructor
  · rw [le_sub_comm,div_le_iff₀ hn']
    linarith [h.1]
  · rw [sub_le_comm,le_div_iff₀ hn']
    linarith [h.2]

end QuantumCommon
