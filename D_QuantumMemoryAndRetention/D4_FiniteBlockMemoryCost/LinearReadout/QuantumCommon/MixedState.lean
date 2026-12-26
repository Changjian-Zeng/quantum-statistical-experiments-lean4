import QuantumCommon.PairFixed
import QuantumCommon.PairGeometry

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem ordered_readout (x y : Fin d → Fin d → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hd : Antitone p) (he : Antitone q) :
    ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ, ∃ w, uniformReadout
      (spectralState x p) (spectralState y q) K w := by
  classical
  let τ := Real.sqrt (1/(4096*(d:ℝ)))
  have ht : τ^2 = 1/(4096*(d:ℝ)) := Real.sq_sqrt (by positivity)
  obtain ⟨a,b,v,z,D,g⟩ := pair_geometry x y p q hx hy nx ny hp hq hd he ht
  exact pair_fixed g

/-- No normalization, invertibility or support comparison of the input matrices is needed. -/
theorem mixed_readout {P Q : Matrix (Fin d) (Fin d) ℂ} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ, ∃ w, uniformReadout P Q K w := by
  obtain ⟨x,p,hx,nx,hp',hd,hP⟩ := ordered_state hp
  obtain ⟨y,q,hy,ny,hq',he,hQ⟩ := ordered_state hq
  rw [← hP,← hQ]
  exact ordered_readout x y p q hx hy nx ny hp' hq' hd he

end QuantumCommon
