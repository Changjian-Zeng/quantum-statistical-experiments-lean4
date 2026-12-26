import QuantumCommon.OrbitLower
import QuantumCommon.OrbitFreqLift
import QuantumCommon.OrbitSpanSwap

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

/-- Symmetrize or detect a nonzero alternating pair, then recurse. -/
theorem qubit_detecting_family (n : ℕ) :
    ∃ (τ : Type) (_ : Fintype τ)
      (K : τ → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
      (∀ x, x ≠ 0 → ∃ t, K t *ᵥ x ≠ 0) ∧
      (∀ t, (K t).rank ≤ n+1) ∧
      ∀ t Q, K t * tensorPowerMat Q n = tensorPowerMat Q n * K t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,?_,?_,?_⟩
    · intro x hx; exact ⟨(),by simpa⟩
    · intro t; simp [rank_one]
    · simp
  | one =>
    refine ⟨Unit,inferInstance,fun _ => 1,?_,?_,?_⟩
    · intro x hx; exact ⟨(),by simpa⟩
    · intro t; simp [rank_one]
    · simp
  | more n ih _ =>
    obtain ⟨τ,ht,K,hn,hr,hc⟩ := ih
    let _ : Fintype τ := ht
    let J := Option (τ × Equiv.Perm (Fin (n+2)))
    let L : J → Matrix (Fin (n+2) → Fin 2) (Fin (n+2) → Fin 2) ℂ
      | none => orbitSym (n+2)
      | some (t,e) => orbitWedgeLift (K t) e
    refine ⟨J,inferInstance,L,?_,?_,?_⟩
    · intro x hx
      by_cases h : orbitSym (n+2) *ᵥ x = 0
      · obtain ⟨e,he⟩ := orbit_wedge_detect hx h
        obtain ⟨t,hk⟩ := hn _ he
        exact ⟨some (t,e),orbitWedgeLift_ne_zero (K t) e hk⟩
      · exact ⟨none,h⟩
    · rintro (_|⟨t,e⟩)
      · exact orbitSym_rank _
      · exact (orbitWedgeLift_rank (K t) e).trans ((hr t).trans (by omega))
    · rintro (_|⟨t,e⟩) Q
      · exact orbitSym_commute _ Q
      · exact orbitWedgeLift_commute (K t) e Q (hc t Q)

variable {σ : Type} {n k : ℕ}

/-- One finite register and one common instrument suffice, even if the
labels are not assumed to form a finite type. -/
theorem qubit_power_memory_upper (X : σ → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : ∀ i, (X i).IsHermitian) (hk : n + 1 ≤ k) :
    ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n) := by
  obtain ⟨τ,ht,K,hn,hr,hc⟩ := qubit_detecting_family n
  let _ : Fintype τ := ht
  exact (memory_rank_iff _ _ _).mpr (rankExact_normalize _ K hn
    (fun t => (hr t).trans hk) (fun i => tensorPowerMat_isHermitian (hx i) n)
    (fun t i => hc t (X i)))

theorem qubit_power_memory_iff (X : σ → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : ∀ i, (X i).PosSemidef) (a b : σ) (ha : (X a).PosDef)
    (hne : X a * X b ≠ X b * X a) :
    ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n) ↔
      n+1 ≤ k :=
  ⟨qubit_power_memory_lower X a b ha (hx b) hne,
    qubit_power_memory_upper X (fun i => (hx i).isHermitian)⟩

end QuantumCommon
