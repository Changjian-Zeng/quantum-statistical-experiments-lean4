import QuantumCommon.Core
import QuantumCommon.Transport
import QuantumCat.Basic

/-! A change of finite basis preserves one common family and its rank bounds. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker
variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k d h : ℕ}

/-- Reindex every branch by the same equivalence on both sides. -/
theorem rankExact_reindex (e : ι ≃ κ) (X : σ → Matrix ι ι ℂ) :
    RankExact k X X ↔ RankExact k (fun i => reindex e e (X i))
      (fun i => reindex e e (X i)) := by
  constructor
  · rintro ⟨Φ,hr,hx⟩
    refine ⟨relabel e.symm e.symm Φ, fun j => (rank_reindex e e (Φ.kraus j)).le.trans
      (hr j), fun i => ?_⟩
    simpa only [reindex_apply, hx i] using relabel_apply e.symm e.symm Φ (X i)
  · rintro ⟨Φ,hr,hx⟩
    refine ⟨relabel e e Φ, fun j => (rank_submatrix_le (Φ.kraus j) e e).trans (hr j),
      fun i => ?_⟩
    have he : (reindex e e (X i)).submatrix e e = X i := by
      ext a b
      simp [reindex_apply]
    have ha := relabel_apply e e Φ (reindex e e (X i))
    rwa [he, hx, he] at ha

/-- On finite ordinal coordinates the two channel structures have
identical branch data and action. -/
theorem rankExact_cat (Y : QuantumCat.Experiment h d) :
    RankExact k Y Y ↔ ∃ Φ : QuantumCat.CPTPMap d d,
      (∀ j, (Φ.K j).rank ≤ k) ∧ ∀ i, Φ.apply (Y i) = Y i := by
  constructor
  · rintro ⟨Φ, hr, hx⟩
    exact ⟨⟨Φ.krausLen,Φ.kraus,Φ.trace_preserving⟩,hr,hx⟩
  · rintro ⟨Φ, hr, hx⟩
    exact ⟨⟨⟨Φ.r,Φ.K⟩,Φ.trace_preserving⟩,hr,hx⟩

/-- Both registers are transported with one product equivalence.
This preserves the branch rank bound even for singular auxiliary inputs. -/
theorem rankExact_expTensor (X : Fin h → Matrix ι ι ℂ) (D : QuantumCat.Experiment h d) :
    RankExact k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) ↔
    (let Z := QuantumCat.expTensor (fun i =>
      Matrix.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (X i)) D
     ∃ Φ : QuantumCat.CPTPMap (Fintype.card ι * d) (Fintype.card ι * d),
       (∀ j, (Φ.K j).rank ≤ k) ∧ ∀ i, Φ.apply (Z i) = Z i) := by
  let e : ι × Fin d ≃ Fin (Fintype.card ι * d) :=
    (Equiv.prodCongr (Fintype.equivFin ι) (Equiv.refl (Fin d))).trans finProdFinEquiv
  rw [rankExact_reindex e]
  exact rankExact_cat (QuantumCat.expTensor (fun i =>
    Matrix.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (X i)) D)

end QuantumCommon
