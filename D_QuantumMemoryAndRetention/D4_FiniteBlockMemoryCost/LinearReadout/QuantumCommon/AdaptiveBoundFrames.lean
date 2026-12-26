import QuantumCommon.AdaptiveParameters
import QuantumCommon.AdaptiveFrames

/-! Two weighted frames realizing the prescribed matrix of inner products. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ} {a b : Fin d → Fin d → ℂ} {W : Fin d → Fin d → Prop} [DecidableRel W]
    {L R D : Matrix (Fin d) (Fin d) ℂ}

theorem adaptive_bound_frames (x y : Fin d → Fin d → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ j, vecProj (y j) = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hd : Antitone p) (he : Antitone q)
    (g : AdaptiveParameters x y a b W L R D) :
    ∃ v z : Fin d → Fin d → ℂ,
      (∑ i, vecProj (v i)) ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      (∑ j, vecProj (z j)) ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      spectralState v p ≤ (((32/31:ℝ)^2:ℝ):ℂ) • spectralState x p ∧
      spectralState z q ≤ (((32/31:ℝ)^2:ℝ):ℂ) • spectralState y q ∧
      ∀ i j, D i j = star (v i) ⬝ᵥ z j := by
  obtain ⟨hv,hP⟩ := adaptive_frames x p L hp hd hx g.tl g.left
  obtain ⟨hz,hQ⟩ := adaptive_frames y q R hq he hy g.tr g.right
  refine ⟨_,_,hv,hz,hP,hQ,fun i j => ?_⟩
  rw [g.entry]
  exact adaptive_entry x y L R i j

end QuantumCommon
