import QuantumCommon.AltCheck
import QuantumCommon.AltSepCover

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

variable {I G P : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {m : ℕ} {T : Finset ℚ}

set_option maxHeartbeats 1200000

omit [Fintype I] in
/-- Pointwise continuity of affine functionals suffices to vary their slack. -/
theorem altSlack_continuous_param [TopologicalSpace P] (f : P → Sq I → ℝ)
    (hf : ∀ C, Continuous fun t => f t C) (d ε : ℝ) :
    Continuous (fun t => altSlack (f t) d ε) := by
  have h : Continuous (fun t => altQuadCoeff (f t)) := by
    apply continuous_matrix
    intro i j
    exact (Complex.continuous_ofReal.comp ((hf _).sub (hf 0))).sub
      ((Complex.continuous_ofReal.comp ((hf _).sub (hf 0))).mul continuous_const)
  have he : Continuous (fun t => altQuadHerm (f t)) :=
    (continuous_const (y := ((1/2:ℝ):ℂ))).smul (h.add h.matrix_conjTranspose)
  exact (he.add (((hf 0).add continuous_const).div_const d |>.smul continuous_const)).neg

/-- Continuous dependence on a positive scalar parameter with the rational
    choices of direction, grid point and equality multipliers held fixed. -/
theorem altCheck_continuous_param [TopologicalSpace P] (u : WinFace X) (v : WinFace Y)
    (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) (w : AltRow u.W v.W → ℚ)
    {g : P → ℝ} (hg : Continuous g) (hp : ∀ t, 0 < g t) :
    Continuous (fun t => altCheck u v (g t) q z w) := by
  apply altSlack_continuous_param
  intro C
  unfold altAugment
  refine Continuous.add ?_ continuous_const
  change Continuous (fun t => ∑ i, altQuad u v (g t) (q i) (altRatVec (z i)) C)
  apply continuous_finsetSum
  intro i _
  have hM : Continuous (fun t => altMatrix u v (g t) (q i) C) := by
    let s := ((q i).val : ℝ)
    have hpow : Continuous (fun t => (g t) ^ (-s)) :=
      hg.rpow_const (fun t => Or.inl (hp t).ne')
    exact (continuous_const (y := s⁻¹)).smul (continuous_const.sub (hpow.smul continuous_const))
  exact Complex.continuous_re.comp (continuous_const.dotProduct
    (hM.matrix_mulVec continuous_const))

theorem altCheck_continuousOn (u : WinFace X) (v : WinFace Y)
    (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) (w : AltRow u.W v.W → ℚ) :
    ContinuousOn (fun c => altCheck u v c q z w) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact altCheck_continuous_param u v q z w continuous_subtype_val (fun c => c.property)

end QuantumCommon


