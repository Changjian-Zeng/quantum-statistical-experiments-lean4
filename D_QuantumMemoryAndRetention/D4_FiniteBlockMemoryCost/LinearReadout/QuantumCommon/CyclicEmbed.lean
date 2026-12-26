import QuantumCommon.RankLift
import QuantumCommon.Parallel
import QuantumCommon.Join

/-! Passing to a common support does not change the rank-constrained
self-conversion problem, even when a separate register is retained. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {σ ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] {k : ℕ}

private theorem cyclic_transfer {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix τ τ ℂ}
    (he : Exact X Y) (hd : Exact Y X) (h : RankExact k Y Y) : RankExact k X X := by
  obtain ⟨E,hE⟩ := he
  obtain ⟨D,hD⟩ := hd
  obtain ⟨Φ,hr,hΦ⟩ := h
  refine ⟨D.comp (Φ.comp E), ?_, ?_⟩
  · intro j
    apply le_trans (Matrix.rank_mul_le_right _ _)
    apply le_trans (Matrix.rank_mul_le_left _ _)
    exact hr _
  · intro i
    rw [CPTPMap.comp_apply, CPTPMap.comp_apply, hE, hΦ, hD]

/-- Exact equivalence transfers rank bounds on the intermediate channel.
No rank restrictions on the two coordinate changes are needed. -/
theorem rankExact_equiv_iff {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix τ τ ℂ}
    (he : Exact X Y) (hd : Exact Y X) : RankExact k X X ↔ RankExact k Y Y :=
  ⟨cyclic_transfer hd he, cyclic_transfer he hd⟩

theorem rankExact_equiv_aux_iff {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix τ τ ℂ}
    (he : Exact X Y) (hd : Exact Y X) (D : σ → Matrix κ κ ℂ) :
    RankExact k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) ↔
    RankExact k (fun i => Y i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i) := by
  have hi : Exact D D := ⟨CPTPMap.id κ, fun i => CPTPMap.id_apply _⟩
  exact rankExact_equiv_iff (exact_kron he hi) (exact_kron hd hi)

variable [Nonempty ι]

/-- The left inverse is trace preserving on the entire ambient space.
Its action on the embedded subspace agrees with compression for every
matrix, with no positivity or normalization assumption. -/
theorem cyclic_isometry_equiv (X : σ → Matrix ι ι ℂ)
    (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1) :
    Exact (fun i => V * X i * Vᴴ) X ∧ Exact X (fun i => V * X i * Vᴴ) := by
  obtain ⟨D,_,hd⟩ := rank_lift (ο := ι) V 1 (Fintype.card ι)
    (fun _ => (1 : Matrix ι ι ℂ)) Fintype.card_pos (fun _ => Matrix.rank_le_card_width _)
    (by simp [hv])
  refine ⟨⟨D,fun i => by simpa using hd (X i)⟩, ?_⟩
  refine ⟨{ krausLen := 1, kraus := fun _ => V, trace_preserving := by simp [hv] }, ?_⟩
  intro i
  change ∑ _ : Fin 1, V * X i * Vᴴ = V * X i * Vᴴ
  rw [Fin.sum_univ_one]

theorem rankExact_isometry_iff (X : σ → Matrix ι ι ℂ)
    (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1) :
    RankExact k (fun i => V * X i * Vᴴ) (fun i => V * X i * Vᴴ) ↔ RankExact k X X := by
  obtain ⟨hd,he⟩ := cyclic_isometry_equiv X V hv
  exact rankExact_equiv_iff hd he

theorem rankExact_isometry_aux_iff (X : σ → Matrix ι ι ℂ) (D : σ → Matrix κ κ ℂ)
    (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1) :
    RankExact k (fun i => (V * X i * Vᴴ) ⊗ₖ D i) (fun i => (V * X i * Vᴴ) ⊗ₖ D i) ↔
    RankExact k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) := by
  obtain ⟨hd,he⟩ := cyclic_isometry_equiv X V hv
  exact rankExact_equiv_aux_iff hd he D

theorem rankExact_isometry_power_iff (X : σ → Matrix ι ι ℂ)
    (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1) (n : ℕ) :
    RankExact k (fun i => tensorPowerMat (V * X i * Vᴴ) n)
      (fun i => tensorPowerMat (V * X i * Vᴴ) n) ↔
    RankExact k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n) := by
  obtain ⟨hd,he⟩ := cyclic_isometry_equiv X V hv
  exact rankExact_equiv_iff (exact_power hd n) (exact_power he n)

theorem rankExact_isometry_power_aux_iff (X : σ → Matrix ι ι ℂ) (D : σ → Matrix κ κ ℂ)
    (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1) (n : ℕ) :
    RankExact k (fun i => tensorPowerMat (V * X i * Vᴴ) n ⊗ₖ D i)
      (fun i => tensorPowerMat (V * X i * Vᴴ) n ⊗ₖ D i) ↔
    RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i) := by
  obtain ⟨hd,he⟩ := cyclic_isometry_equiv X V hv
  exact rankExact_equiv_aux_iff (exact_power hd n) (exact_power he n) D

end QuantumCommon
