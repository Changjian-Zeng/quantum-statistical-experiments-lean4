import AcoBase
import QuantumCommon.MeanFrameRebase

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

theorem f_compress {K : Bool → Sq G} (hk : ∀ i, IsQuantumState (K i))
    (hr : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (B : Bool → Sq J),
      Fintype.card J ≤ Fintype.card G ∧ (∀ i, (B i).PosDef) ∧ Exact K B ∧ Exact B K := by
  have hdom (i j : Bool) : supportedIn (K i) (K j) :=
    domain_of_range (hk i).1 (hk j).1 (hr i j).le
  obtain ⟨J,hf,hd,hn,V,hi,_,hp,hb,h₁,h₂⟩ :=
    frame_rebase_isometry false hk (fun i => hdom i false)
  refine ⟨J,hf,hd,hn,fun i => Vᴴ*K i*V,?_,?_,h₁,h₂⟩
  · have h := (Matrix.rank_mul_le_right Vᴴ V).trans (Matrix.rank_le_card_height V)
    rwa [hi,Matrix.rank_one] at h
  intro i
  have hx := (hb i).1
  obtain ⟨T,hT⟩ := exact_positive h₁
  have hy := domain_map T (hdom false i)
  rw [hT,hT] at hy
  have hz := domain_range hp.posSemidef hx hy
  apply hx.posDef_iff_isUnit.mpr
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  exact hz (Matrix.mulVec_surjective_iff_isUnit.mpr hp.isUnit v)

end ArithmeticCriticalObstruction
