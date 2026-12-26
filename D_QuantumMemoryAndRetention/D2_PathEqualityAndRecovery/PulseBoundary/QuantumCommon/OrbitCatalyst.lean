import QuantumCommon.OrbitRankCompression
import QuantumCommon.OrbitPhysicalCat
import QuantumCommon.OrbitSpanTrivial
import QuantumCommon.OrbitFaithful
import QuantumCommon.OrbitUpper

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k n d : ℕ}

/-- Compression at fixed branch rank, including different auxiliary supports. -/
theorem orbit_rank_compression (Y : Fin 2 → Matrix ι ι ℂ)
    (hy : ∀ i, (Y i).PosDef) (ht : ∀ i, (Y i).trace = 1)
    (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : RankExact k (fun i => Y i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i)) :
    ∃ m, 0 < m ∧ m ≤ d ∧ ∃ L : QuantumCat.Experiment 2 m,
      (∀ i, (L i).PosDef ∧ (L i).trace = 1) ∧
      RankExact k (fun i => Y i ⊗ₖ L i) (fun i => Y i ⊗ₖ L i) ∧
      (D 0 * D 1 = D 1 * D 0 → L 0 * L 1 = L 1 * L 0) := by
  have hY := cat_faithful_reindex Y hy ht
  obtain ⟨m,L,hm,hle,hL,hc,hco⟩ :=
    QuantumCat.branch_compress_nonorthogonal_catalyst_to_faithful
      (k := k) hY (orbit_cat_valid _ hY) hd ((rankExact_expTensor Y D).mp h)
  exact ⟨m,hm,hle,L,(orbit_cat_faithful_iff L).mp hL,(rankExact_expTensor Y L).mpr hc,hco⟩

theorem qubit_catalyst_rank_lower (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0)
    (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n + 1 ≤ k := by
  obtain ⟨m,hm,_,L,hL,hc,_⟩ := orbit_rank_compression (fun i => tensorPowerMat (X i) n)
    (fun i => tensorPowerMat_posDef (hp i) n)
    (fun i => by rw [tensorPowerMat_trace,ht,one_pow]) D hd h
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact qubit_product_rank_lower X L 0 1 (hp 0) (hp 1).posSemidef hne
    (hL 0).1 (hL 1).1 hc

theorem qubit_catalyst_memory_lower (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0)
    (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n + 1 ≤ k := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd.1⟩⟩
  exact qubit_catalyst_rank_lower X hp ht hne D hd ((memory_rank_iff _ _ _).mp h)

/-- The same threshold with arbitrary finite auxiliary dimension.
The upper bound is attained by choosing a one-dimensional register. -/
theorem qubit_optional_catalyst_iff (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0) :
    (∃ m, ∃ D : QuantumCat.Experiment 2 m, QuantumCat.IsPairwiseNonOrthogonal D ∧
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) ↔ n + 1 ≤ k := by
  constructor
  · rintro ⟨m,D,hd,h⟩
    exact qubit_catalyst_memory_lower X hp ht hne D hd h
  · intro hk
    refine ⟨1,trivialOrb,trivialOrb_nonorthogonal,(memory_rank_iff _ _ _).mpr ?_⟩
    exact rankExact_trivialOrb ((memory_rank_iff _ _ _).mp
      (qubit_power_memory_upper X (fun i => (hp i).isHermitian) hk))

end QuantumCommon
