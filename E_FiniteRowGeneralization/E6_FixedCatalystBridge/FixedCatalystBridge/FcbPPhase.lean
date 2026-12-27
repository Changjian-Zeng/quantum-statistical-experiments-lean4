import FcbPReady

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

open CatalystCenterPetz

theorem phase_rate {P : ℕ → ℕ → Prop} (hu : ∀ n m, P n m → m ≤ n)
    (hl : ∀ n m, m < n → P n m) : asymptoticRateOf P = 1 := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    have he : r ≤ 1 := by
      by_contra! h
      obtain ⟨t,ht,ht'⟩ := exists_between h
      obtain ⟨N,hN⟩ := hr.2 t ht'
      obtain ⟨m,hm,hp⟩ := hN (N+1) (Nat.le_succ _)
      have hle : (m:ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast hu _ _ hp
      exact (lt_mul_of_one_lt_left (by positivity) ht).not_ge (hm.trans hle)
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
  apply le_sSup
  refine ⟨1,⟨zero_le_one,fun r hr => ?_⟩,ENNReal.ofReal_one.symm⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (1-r))
  refine ⟨N+1,fun n hn => ⟨n-1,?_,hl _ _ (by omega)⟩⟩
  have hle : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hm := (div_lt_iff₀ (sub_pos.mpr hr)).mp (hN.trans_le hle)
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  linarith

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    {x : Fin 3 → I → ℂ} {y : Fin 3 → D → ℂ} {ζ : ℂ}

theorem phase_classification
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (h01 : star (x 0) ⬝ᵥ x 1 = 1/2) (h02 : star (x 0) ⬝ᵥ x 2 = 1/2)
    (h12 : star (x 1) ⬝ᵥ x 2 = 1/2) (k01 : star (y 0) ⬝ᵥ y 1 = 1/2)
    (k02 : star (y 0) ⬝ᵥ y 2 = 1/2) (k12 : star (y 1) ⬝ᵥ y 2 = ζ/2)
    (hz : ‖ζ‖ = 1) :
    (∀ n m, preparedBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m ↔ m ≤ n) ∧
    (∀ n m, plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m ↔
      m < n ∨ m = n ∧ ζ^n = 1) ∧
    (∀ n m, commonCatalyticBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m ↔
      m < n ∨ m = n ∧ ζ^n = 1) ∧
    asymptoticRateOf (plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i))) = 1 := by
  have hp := phase_plain hx hy h01 h02 h12 k01 k02 k12 hz
  have hc := pure_target_iff (fun i => ray_state (hx i)) hy
  exact ⟨phase_prepared hx hy h01 h02 h12 k01 k02 k12 hz,hp,
    fun n m => (hc n m).trans (hp n m),
    phase_rate (fun _ _ => phase_upper h01 k01) (fun n m h => (hp n m).mpr (Or.inl h))⟩

end FixedCatalystBridge

