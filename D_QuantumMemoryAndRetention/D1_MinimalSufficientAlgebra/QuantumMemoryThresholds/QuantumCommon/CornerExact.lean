import QuantumCommon.CornerMain
import QuantumCommon.CornerCover
import QuantumCommon.CornerAugment
import QuantumCommon.OrbitPhysicalProd

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open CatalystCenterPetz
variable {N k : ℕ} {σ : Type} {d : Fin N → ℝ}
    {X : σ → Matrix (Fin N) (Fin N) ℂ} {E A B : Matrix (Fin N) (Fin N) ℂ}

/-- The row algebra is computed on the original register, without an
unknown channel or an auxiliary decomposition. -/
def blockBound (k : ℕ) (X : σ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ E, IsMinProjIn (rowComm X) E → E.rank ≤ k

theorem faithful_resolution (hn : 0 < N) (hx : ∀ i, (X i).IsHermitian) (a : σ)
    (ha : (X a).PosDef) (h : RankExact k X X) : smallResolution k X := by
  obtain ⟨p,U,hu,he,hp,_⟩ := orbit_aux_diag ha ha
  let Y := fun i => Uᴴ * X i * U
  have hy (i) : (Y i).IsHermitian := by
    unfold Y
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (hx i).eq,Matrix.mul_assoc]
  have hY : RankExact k Y Y := rankExact_unitary X U hu h
  refine resolution_rotate U hu (minimal_resolution hn hy ?_)
  exact fun _ e => diagonal_minimal_bound hp hy a he hY e

theorem faithful_block_iff (hn : 0 < N) (hx : ∀ i, (X i).IsHermitian) (a : σ)
    (ha : (X a).PosDef) : RankExact k X X ↔ blockBound k X := by
  constructor
  · intro h _ he
    exact resolution_bounds_minimal hx (faithful_resolution hn hx a ha h) he
  · exact fun h => resolution_rank hx (minimal_resolution hn hx h)

theorem span_block_iff (hn : 0 < N) (hx : ∀ i, (X i).IsHermitian)
    (hp : A ∈ Submodule.span ℂ (Set.range X)) (ha : A.PosDef) :
    RankExact k X X ↔ blockBound k X := by
  have hh := faithful_block_iff (k := k) hn
    (cornerAdjoin_hermitian X ha.isHermitian hx) none (show (cornerAdjoin X A none).PosDef from ha)
  unfold blockBound at hh ⊢
  rwa [cornerAdjoin_rankExact_iff X hp,cornerAdjoin_rowComm X hp] at hh

end QuantumCommon
