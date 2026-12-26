import QuantumCommon.BandUniform
import QuantumCommon.PhaseComparisonUniform
import QuantumCommon.BandRank

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

def bandSpot (x y η L M w D A : ℝ) (h i j : ℕ) : Prop :=
  let u := (i:ℝ)/h
  let v := (j:ℝ)/h
  0 < h ∧ (u,v) ∈ phaseRegion x y η ∧ 0 < phaseDeficit x y u v ∧
    M ≤ h * (√(phaseDeficit x y u v))^3 ∧
    4*D*A ≤ w * (L * phaseScale x y h u v)

theorem band_spot {η x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1) (hη : 0 < η) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ ∀ {w D A : ℝ} {h i j : ℕ}, 0 ≤ w →
    bandSpot x y η L M w D A h i j → 4*D*A ≤ w * spinEntry x y h i j := by
  obtain ⟨L,_,M,hL,_,hM,h⟩ := phase_uniform hx hy hu hη
  refine ⟨L,M,hL,hM,?_⟩
  intro w D A n i j hw hb
  obtain ⟨hn,hr,hd,hm,hb⟩ := hb
  exact hb.trans (mul_le_mul_of_nonneg_left ((h n i j hn hr hd).2 hm) hw)

end QuantumCommon
