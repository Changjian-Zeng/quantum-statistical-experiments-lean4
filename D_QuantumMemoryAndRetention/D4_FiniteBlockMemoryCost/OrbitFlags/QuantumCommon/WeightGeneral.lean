import QuantumCommon.WeightLower
import QuantumCommon.OrbitCatalyst

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k n d : ℕ}

/-- The bound applies even if the second row is singular and the full
experiment has additional rows. -/
theorem noncommuting_power_lower [Nonempty ι] {σ : Type}
    (X : σ → Matrix ι ι ℂ) (a b : σ) (ha : (X a).PosDef)
    (hb : (X b).PosSemidef) (hne : X a * X b ≠ X b * X a)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n)
      (fun i => tensorPowerMat (X i) n)) : n+1 ≤ k := by
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp h
  let Y := ![X a,X b]
  have hh : RankExact k (fun i => tensorPowerMat (Y i) n)
      (fun i => tensorPowerMat (Y i) n) :=
    ⟨Φ,hr,fun i => by fin_cases i; exact hΦ a; exact hΦ b⟩
  exact weight_product_rank Y trivialOrb 0 1 ha hb hne
    Matrix.PosDef.one Matrix.PosDef.one (rankExact_trivialOrb hh)

/-- Compress the auxiliary without altering the input family.
The joint rank of all transmitted registers is charged. -/
theorem noncommuting_catalyst_rank (X : Fin 2 → Matrix ι ι ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0)
    (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n + 1 ≤ k := by
  obtain ⟨m,hm,_,L,hL,hc,_⟩ := orbit_rank_compression (fun i => tensorPowerMat (X i) n)
    (fun i => tensorPowerMat_posDef (hp i) n)
    (fun i => by rw [tensorPowerMat_trace,ht,one_pow]) D hd h
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact weight_product_rank X L 0 1 (hp 0) (hp 1).posSemidef hne
    (hL 0).1 (hL 1).1 hc

theorem noncommuting_catalyst_lower [Nonempty ι] (X : Fin 2 → Matrix ι ι ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0)
    (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n + 1 ≤ k := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd.1⟩⟩
  exact noncommuting_catalyst_rank X hp ht hne D hd ((memory_rank_iff _ _ _).mp h)

end QuantumCommon
