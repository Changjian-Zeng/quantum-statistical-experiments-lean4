import QuantumCommon.ArcRelative

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {U V W X Y : Matrix (Fin 2) (Fin 2) ℂ}
variable {p q c s u v ℓ a b r z i j : ℝ}

def arcRotate (W : Matrix (Fin 2) (Fin 2) ℂ) (c s p : ℝ) :=
  W * spinBits c s * spinDiag p 1 * (W * spinBits c s)ᴴ

theorem arc_rotated {z : ℝ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    (hc : c^2+s^2=1) (hz : 0 ≤ z) (hz' : z ≤ 1/2) (hp : 0 < p) (hp' : p < 1/2) :
    arcRelative (V * spinDiag z 1 * Vᴴ) (arcRotate W c s p) =
    arcField p z (s*(Wᴴ*V) 0 0 - c*(Wᴴ*V) 1 0) := by
  rw [arcRotate,arc_relative_formula (arc_unit_pair hW (spin_bits_unit hc)) hV hz hz' hp hp',
    arc_minor]

set_option maxHeartbeats 800000 in
theorem arc_matrix_identity (hW : Wᴴ * W = 1)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : c^2+s^2=1) (h : arcTie p q c s u v ℓ a b r)
    (hX : IsQuantumState X) :
    a * arcRelative X (W * spinDiag p 1 * Wᴴ) + b * arcRelative X (arcRotate W c s q) =
      (a+b) * (bandLevel p q s a b r ℓ + arcRelative X (arcRotate W v u r)) := by
  obtain ⟨V,z,hV,hz,hz',rfl⟩ := spin_diagonalize X hX
  have ht := h
  obtain ⟨_,_,_,hv,_,_,_,_,hr,hr',_⟩ := ht
  rw [arc_relative_formula hW hV hz hz' hp hp',
    arc_rotated hW hV hc hz hz' hq hq',arc_rotated hW hV (by linarith : v^2+u^2=1) hz hz' hr hr']
  exact arc_complex_identity hp hp' hq hq' h hz hz' (arc_column (arc_change hW hV))

end QuantumCommon
