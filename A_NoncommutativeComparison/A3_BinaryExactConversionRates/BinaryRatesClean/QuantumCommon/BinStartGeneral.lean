import QuantumCommon.BinStartClassical

/-! Exact finite classical factorization when the second target is pure. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X Z : Sq I} {Y : Sq G} {u : G → ℂ}

theorem binStart_classical_necessary (p : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hu : star u ⬝ᵥ u = 1)
    (h : ∃ m : ℕ, ∃ w : Fin 2 → Fin m → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) ![Y,vecProj u]) :
    (Y - ((binMiss X Z ^ p : ℝ):ℂ) • vecProj u).PosSemidef := by
  obtain ⟨m,w,h₁,h₂⟩ := h
  have hs : (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) =
      ![tensorPowerMat X p,tensorPowerMat Z p] := by funext i; fin_cases i <;> rfl
  rw [hs] at h₁
  have htx := tensorPowerMat_isQuantumState hx p
  obtain ⟨D,hd,he,hdm⟩ := binStart_reduce htx (tensorPowerMat_isQuantumState hz p)
    hu w h₁ h₂
  have hm := binMiss_optimal p hx hz hd he
  have hl : (0:ℂ) ≤ ((1-D) * tensorPowerMat X p).trace - ((binMiss X Z ^ p:ℝ):ℂ) := by
    rw [hd.compl.trace_real htx, ← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr hm
  have hv := hdm.add ((vecProj_posSemidef u).smul hl)
  rw [sub_smul, sub_add_sub_cancel] at hv
  exact hv

/-- The number of letters in a finite classical intermediate is unrestricted.
    Two letters always suffice, with the same source length. -/
theorem binStart_general (p : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hy : IsQuantumState Y) (hu : star u ⬝ᵥ u = 1) :
    (∃ m : ℕ, ∃ w : Fin 2 → Fin m → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) ![Y,vecProj u]) ↔
    (Y - ((binMiss X Z ^ p : ℝ):ℂ) • vecProj u).PosSemidef := by
  refine ⟨binStart_classical_necessary p hx hz hu, ?_⟩
  intro h
  have hp : IsQuantumState (vecProj u) :=
    ⟨vecProj_posSemidef _, by rw [vecProj,trace_vecMulVec,dotProduct_comm,hu]⟩
  obtain ⟨he,hz',ht,hq,hr⟩ := binMiss_data (Z := Z) hx
  exact ⟨2,(fun i j => (flagLaw (1 - binMiss X Z ^ p) i j : ℂ)),
    binFlag_supply p hx hz he hz' ht hq hr,
    (binStart_prepare hy hp (pow_nonneg hq p) (pow_le_one₀ hq hr)).mpr h⟩

end QuantumCommon
