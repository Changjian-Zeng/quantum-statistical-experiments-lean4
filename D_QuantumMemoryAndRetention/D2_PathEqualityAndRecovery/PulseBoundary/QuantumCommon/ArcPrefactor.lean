import QuantumCommon.ArcAmplitude
import QuantumCommon.BandCap

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


def arcRates (c s η U : ℝ) : Prop :=
  ∀ x y : ℝ, (x,y) ∈ phaseRegion c s (2*η) →
    phaseRate c s x y ≤ U*(√(phaseDeficit c s x y))^3

theorem arc_rates {c s η : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hu : c^2+s^2=1) (hη : 0 < η) : ∃ U : ℝ, 0 < U ∧ arcRates c s η U := by
  obtain ⟨_,U,_,hU,h⟩ := phase_rate_uniform hc hs hu (show 0 < 2*η by positivity)
  exact ⟨U,hU,fun x y hh => (h x y hh).2⟩

theorem arc_prefactor {n : ℕ} (k : Fin (n/2+1)) {p q c s η B M L w K t f C U : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hC : 0 < C) (hL : 0 < L)
    (hK : 0 < K) (hB : 0 < B) (hU : 0 < U) (hu : arcRates c s η U)
    (hw' : 32*(1+U*(B/K)^3) ≤ w) (hn' : 4*C*√(B/K)/L ≤ n/w^3)
    (ht : phaseTop c s η (spinSlope p) (spinSlope q) B M L (n-2*k.val)
      (spinEnergy p n k.val) (spinEnergy q n k.val) w K t f C
      (bandCap n p q c s w L t f C k)) :
    (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*((w/32)/w^3)) ≤ bandCap n p q c s w L t f C k := by
  obtain ⟨hh,hreg,hd,_,hb,_⟩ := ht
  rw [mul_assoc,mul_comm K] at hb
  exact arc_amplitude (by positivity) (by exact_mod_cast hh)
    (by exact_mod_cast (Nat.sub_le n (2*k.val))) hw (div_pos hB hK) hU hC hL
    hd ((le_div_iff₀ hK).mpr hb) (hu _ _ hreg) hw' hn'

end QuantumCommon
