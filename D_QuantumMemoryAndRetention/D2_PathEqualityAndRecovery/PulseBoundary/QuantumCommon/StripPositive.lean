import QuantumCommon.DriftRegion
import QuantumCommon.StripSourceFactor
import QuantumCommon.DriftLift

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


theorem strip_positive {H : ℝ × ℝ × ℝ → ℝ} (hc : ContinuousAt H (V,V,r))
    (hp : 0 < H (V,V,r)) :
    ∃ R : ℝ, 0 < R ∧ ∀ d z t f : ℝ, 0 ≤ d → d+|z-r| < R →
      d/4 ≤ V-t → V-t ≤ 4*d → d/4 ≤ V-f → V-f ≤ 4*d → 0 < H (t,f,z) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds hp))
  refine ⟨ε/4,by positivity,?_⟩
  intro d z t f hd hz ht ht' hf hf'
  apply h (y:=(t,f,z))
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  obtain ⟨hl,hr⟩ := abs_lt.mp (show |z-r| < ε/4 by linarith)
  have he := abs_nonneg (z-r)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

def stripCoordinates (p q : ℝ) (X : ℝ × ℝ × ℝ) :=
  (arcCut p X.2.2 X.1,arcCut q X.2.2 X.2.1)

def stripSquare (p q c s : ℝ) (X : ℝ × ℝ × ℝ) :=
  stripSignedSquare c s (stripCoordinates p q X).1 (stripCoordinates p q X).2

def stripFactor (p q c s : ℝ) (X : ℝ × ℝ × ℝ) :=
  (1-2*X.2.2)*stripSignedFactor c s (stripCoordinates p q X).1 (stripCoordinates p q X).2

theorem strip_smooth {η : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hη : 0 < η) (hr : r < 1/2)
    (hp : ContDiffAt ℝ 2 (fun X : ℝ × ℝ × ℝ => arcCut p X.2.2 X.1) (V,V,r))
    (hq : ContDiffAt ℝ 2 (fun X : ℝ × ℝ × ℝ => arcCut q X.2.2 X.2.1) (V,V,r))
    (hzero : phaseDeficit x y (arcCut p r V) (arcCut q r V) = 0)
    (hreg : (arcCut p r V,arcCut q r V) ∈ phaseRegion x y η) :
    ContDiffAt ℝ 2 (stripSquare p q x y) (V,V,r) ∧
    ContDiffAt ℝ 2 (stripFactor p q x y) (V,V,r) ∧ 0 < stripFactor p q x y (V,V,r) := by
  have hpair : ContDiffAt ℝ 2 (stripCoordinates p q) (V,V,r) := hp.prodMk hq
  have h₁ := strip_square_smooth hη hreg
  have h₂ := strip_factor_smooth hx hy hu hη hreg hzero
  refine ⟨h₁.comp (f:=stripCoordinates p q) (V,V,r) hpair,?_,mul_pos (by change 0 < 1-2*r; linarith)
    (strip_signed_factor_pos hx hy hu hη hreg hzero)⟩
  have hz : ContDiffAt ℝ 2 (fun X : ℝ × ℝ × ℝ => 1-2*X.2.2) (V,V,r) := by fun_prop
  exact hz.mul (h₂.comp (f:=stripCoordinates p q) (V,V,r) hpair)

end QuantumCommon
