import NcDecodeBase

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}

theorem register_dim (m l : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Register m l Q) =
      ∑ j ∈ range (l+1), m.choose j * Fintype.card Q ^ j := by
  let V := (univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ l
  have hv (S : Finset (Fin m)) : S ∈ V ↔ S.card ≤ l := by simp [V]
  have hw : ∀ S ∈ V, S.card ∈ range (l+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le ((hv _).mp hs))
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_coe]
  rw [← sum_subtype V hv (fun S => Fintype.card Q ^ S.card),
    ← sum_fiberwise_of_maps_to hw]
  refine sum_congr rfl fun j hj => ?_
  have h : V.filter (fun S => S.card = j) = powersetCard j (univ : Finset (Fin m)) := by
    ext S
    simp only [mem_filter,hv,mem_powersetCard,subset_univ,true_and]
    exact and_iff_right_of_imp (fun he => he ▸ Nat.le_of_lt_succ (mem_range.mp hj))
  rw [h]
  calc
    _ = ∑ _ ∈ powersetCard j (univ : Finset (Fin m)), Fintype.card Q ^ j :=
      sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

theorem register_dim_le (m l : ℕ) (Q : Type) [Fintype Q] {d : ℕ} (h : Fintype.card Q ≤ d) :
    Fintype.card (Register m l Q) ≤ ∑ j ∈ range (l+1), m.choose j * d ^ j := by
  rw [register_dim]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem sparse_dimensions (m l : ℕ) (U Q : Type) [Fintype U] [Fintype Q] :
    Fintype.card (Register m l Q) ≤
      ∑ j ∈ range (l+1), m.choose j * Fintype.card (U ⊕ Q) ^ j ∧
    Fintype.card (Fin l → U) ≤ Fintype.card (U ⊕ Q) ^ l ∧
    Fintype.card (Fin l → U ⊕ Q) = Fintype.card (U ⊕ Q) ^ l := by
  refine ⟨register_dim_le m l Q (by simp),?_,by simp⟩
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left (by simp) _

end NoncommutingTargetRates
