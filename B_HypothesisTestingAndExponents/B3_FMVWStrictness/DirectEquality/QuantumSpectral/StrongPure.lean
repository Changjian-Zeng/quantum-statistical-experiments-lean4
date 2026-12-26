import QuantumSpectral.PhaseExampleData

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set

def PureWord (v : Fin 2 → ℂ) (n : ℕ) : Fin (2^n) → ℂ :=
  fun i => ∏ j, v (tupleEquivPow 2 n i j)

def PureSet (T : Set (Space 2)) := {v : Fin 2 → ℂ | vecMulVec v (star v) ∈ T}

def pureSpan (T : Set (Space 2)) (n : ℕ) :=
  Submodule.span ℂ (range fun v : ↥(PureSet T) => PureWord v.val n)

theorem pure_continuous (n : ℕ) : Continuous (fun v => PureWord v n) := by
  apply continuous_pi
  intro i
  exact continuous_finsetProd _ fun j _ => continuous_apply _

theorem pure_tensor (v : Fin 2 → ℂ) (n : ℕ) :
    matTensorPow (vecMulVec v (star v)) n = vecMulVec (PureWord v n) (star (PureWord v n)) := by
  ext i j
  obtain ⟨x,rfl⟩ := (tupleEquivPow 2 n).symm.surjective i
  obtain ⟨y,rfl⟩ := (tupleEquivPow 2 n).symm.surjective j
  rw [matTensorPow_apply_tuple]
  simp only [PureWord, vecMulVec_apply, Pi.star_apply, Equiv.apply_symm_apply,
    Finset.prod_mul_distrib, ← star_prod]

/-- The weight counts the second coordinate; the other positions contribute
the first coordinate, including when one of the entries vanishes. -/
theorem pure_word_weight (v : Fin 2 → ℂ) (n : ℕ) (i : Fin (2^n)) :
    PureWord v n i = v 0 ^ (n - phaseWeight n i) * v 1 ^ phaseWeight n i := by
  let x := tupleEquivPow 2 n i
  have split (a : Fin 2) : v a = v 0 ^ (1-a.val) * v 1 ^ a.val := by
    fin_cases a <;> simp
  have count : (∑ j, (1 - (x j).val)) + phaseWeight n i = n := by
    change (∑ j, (1 - (x j).val)) + ∑ j, (x j).val = n
    rw [← Finset.sum_add_distrib]
    have one (j) : 1 - (x j).val + (x j).val = 1 :=
      Nat.sub_add_cancel (Nat.le_of_lt_succ (x j).isLt)
    simp [one]
  have eq : (∑ j, (1 - (x j).val)) = n - phaseWeight n i := by omega
  change (∏ j, v (x j)) = _
  calc
    _ = ∏ j, (v 0 ^ (1-(x j).val) * v 1 ^ (x j).val) :=
      Finset.prod_congr rfl fun j _ => split (x j)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, eq]; rfl

theorem pureSpan_bound (T : Set (Space 2)) (n : ℕ) :
    Module.finrank ℂ (pureSpan T n) ≤ n+1 := by
  let k (i : Fin (2^n)) : Fin (n+1) := ⟨phaseWeight n i, Nat.lt_succ_of_le (phase_weight_le n i)⟩
  let L : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (2^n) → ℂ) :=
    { toFun := fun u i => u (k i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le : pureSpan T n ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact ⟨fun j => v.val 0 ^ (n-j.val) * v.val 1 ^ j.val,
      funext fun i => (pure_word_weight v.val n i).symm⟩
  refine (Submodule.finrank_mono le).trans (L.finrank_range_le.trans_eq ?_)
  rw [Module.finrank_pi (R := ℂ), Fintype.card_fin]

end QuantumSpectral
