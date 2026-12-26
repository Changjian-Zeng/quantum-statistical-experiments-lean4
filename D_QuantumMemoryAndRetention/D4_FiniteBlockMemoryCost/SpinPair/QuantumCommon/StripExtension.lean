import QuantumCommon.StripIdentity
import QuantumCommon.StripPositive

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


def stripLift (p q x y : ℝ) (X : ℝ × ℝ × ℝ) :=
  driftLift (stripSquare p q x y X) (stripFactor p q x y X)

theorem strip_extension
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ) :
    ∃ R : ℝ, 0 < R ∧
      driftExtension p q x y V r R (fun t f z => stripLift p q x y (t,f,z)) ∧
      ContDiffAt ℝ 2 (stripLift p q x y) (V,V,r) := by
  obtain ⟨hp₀,hq₀,hzero,R,η,hR,hη,hreg⟩ := drift_region hp hp' hq hq' hx hy hu htie hV
  obtain ⟨hr,hr'⟩ := hreg 0 r V V le_rfl (by simpa using hR) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hT,hH,hpos⟩ := strip_smooth hx hy hu hη hr hp₀ hq₀ hzero hr'
  obtain ⟨R',hR',hpos'⟩ := strip_positive hH.continuousAt hpos
  refine ⟨min R R',lt_min hR hR',?_,drift_lift_smooth hT hH hpos⟩
  intro d z t f hd hz ht ht' hf hf'
  obtain ⟨hz,hz'⟩ := lt_min_iff.mp hz
  have hreg' := (hreg d z t f hd hz ht ht' hf hf').2
  have hT' : 0 ≤ stripSquare p q x y (t,f,z) := strip_square_nonneg hx hy hη hreg'
  have hH' := hpos' d z t f hd hz' ht ht' hf hf'
  obtain ⟨hn,he⟩ := drift_lift hT' hH'
  refine ⟨hn,?_⟩
  apply Eq.trans _ he
  unfold stripCost
  rw [strip_identity hx hy hu hη hreg']
  change (1-2*z)*(_*_ * _) = _ * ((1-2*z)*_)
  exact mul_left_comm _ _ _

end QuantumCommon
