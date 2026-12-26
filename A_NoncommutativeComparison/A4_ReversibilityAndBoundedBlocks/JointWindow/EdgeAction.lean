import OpenEdge
import FactorAction
import RealSubspace

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Topology Filter NormedSpace
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {K : Set ℝ} {S : LineData d} {V : Submodule ℝ (Space d)}

theorem openTrace_action (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hw : ∀ᵐ t ∂circleLaw, ∃ X ∈ V, circleData S.P t = exp X)
    (u : ℝ) (hu : u ∉ K) (Y : Space d) (hy : Y ∈ V) :
    (openTrace S u)ᴴ * Y * openTrace S u ∈ V := by
  obtain ⟨Q,hq,fix,_⟩ := trace_projection hh
  let F (x : ℝ) := (openTrace S x)ᴴ * Y * openTrace S x
  have he : (fun x => Q (F x)) =ᵐ[volume.restrict Kᶜ] F := by
    apply (ae_restrict_iff' hk.isClosed.measurableSet.compl).mpr
    filter_upwards [openTrace_ae hk hs,openTrace_inverse_ae hk hs,
      arcInverse_ae (S.pair.inverse_action_all hh cl hw)] with x hx hx' ht ho
    apply fix
    change (openTrace S x)ᴴ * Y * openTrace S x ∈ _
    rw [← hx' ho,← hx ho]
    exact ht Y hy
  have hc := openTrace_continuous hk hs
  have hf : ContinuousOn F Kᶜ := (hc.star.mul continuousOn_const).mul hc
  have eq : Q (F u) = F u := Measure.eqOn_open_of_ae_eq he hk.isClosed.isOpen_compl
    (Q.continuous_of_finiteDimensional.comp_continuousOn hf) hf hu
  have hm : F u ∈ complexForm V := eq ▸ hq _
  apply real_of_hermitian hh hm
  change ((openTrace S u)ᴴ * Y * openTrace S u)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (show Y.IsHermitian from hh hy).eq,← Matrix.mul_assoc]

end LieMemory
