import QuantumCommon.TensorRange
import Mathlib.LinearAlgebra.Vandermonde

/-! A binary tensor orbit contains an independent family at times zero through n. -/
namespace QuantumCommon
open Matrix

private theorem sampled_powers_independent {α : Type} {m : ℕ}
    (v : Fin m → α → ℂ) (x : Fin m → α) (z c : Fin m → ℂ)
    (hz : Function.Injective z) (hc : ∀ i, c i ≠ 0)
    (h : ∀ i j, v j (x i) = z i ^ j.val * c i) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hu : IsUnit (vandermonde z) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (det_vandermonde_ne_zero_iff.mpr hz))
  suffices a = 0 from congrFun this j
  apply mulVec_injective_of_isUnit hu
  rw [mulVec_zero]
  funext i
  apply mul_right_cancel₀ (hc i)
  have hax := congrFun ha (x i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, Pi.zero_apply] at hax
  rw [Pi.zero_apply, zero_mul, mulVec, dotProduct, Finset.sum_mul]
  simp only [vandermonde_apply, mul_comm _ (a _), mul_assoc]
  exact hax

/-- The evaluation points are the words starting with k zeros and ending with ones. -/
private def orbitSample {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : Fin 2 :=
  if i.val < k.val then 0 else 1

private theorem orbitSample_strict (n : ℕ) {r : Fin 2 → ℝ}
    (hp : 0 < r 1) (hlt : r 1 < r 0) :
    StrictMono (fun k : Fin (n + 1) => ∏ i, r (orbitSample k i)) := by
  intro k l hkl
  have h : k.val < l.val := hkl
  let j : Fin n := ⟨k.val, by omega⟩
  have hpos (i : Fin n) : 0 < r (orbitSample k i) := by
    unfold orbitSample
    split
    · exact hp.trans hlt
    · exact hp
  have hle (i : Fin n) : r (orbitSample k i) ≤ r (orbitSample l i) := by
    by_cases hi : i.val < k.val
    · simp [orbitSample, hi, hi.trans h]
    · simp only [orbitSample, ite_eq_right hi]
      split
      · exact hlt.le
      · exact le_rfl
  have hj : r (orbitSample k j) < r (orbitSample l j) := by
    simpa [orbitSample, j, h] using hlt
  have hprod (s : Finset (Fin n)) :
      (∏ i ∈ s, r (orbitSample k i)) ≤ ∏ i ∈ s, r (orbitSample l i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hle i) ih (Finset.prod_pos fun a _ => hpos a).le
        ((hpos i).trans_le (hle i)).le
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => r (orbitSample l i)) (Finset.mem_univ j)]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hj
    (hprod _)
    (hpos j).le (Finset.prod_pos fun i _ => (hpos i).trans_le (hle i))

/-- The first n+1 orbit points are independent, including for the empty word. -/
theorem orbit_word_independent (n : ℕ) {r : Fin 2 → ℝ} {w : Fin 2 → ℂ}
    (hp : 0 < r 1) (hlt : r 1 < r 0) (hw : ∀ i, w i ≠ 0) :
    LinearIndependent ℂ
      (fun t : Fin (n + 1) => wordVec (fun i => (r i : ℂ) ^ t.val * w i) n) := by
  refine sampled_powers_independent _ orbitSample
    (fun k => ((∏ i, r (orbitSample k i) : ℝ) : ℂ))
    (fun k => wordVec w n (orbitSample k)) ?_ ?_ ?_
  · exact Complex.ofReal_injective.comp (orbitSample_strict n hp hlt).injective
  · exact fun k => Finset.prod_ne_zero_iff.mpr fun i _ => hw _
  · intro k t
    simp only [wordVec, Finset.prod_mul_distrib, Finset.prod_pow, Complex.ofReal_prod]

/-- All points must lie in the image of one and the same branch. -/
theorem orbit_word_rank {n : ℕ} {r : Fin 2 → ℝ} {w : Fin 2 → ℂ}
    {L : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hp : 0 < r 1) (hlt : r 1 < r 0) (hw : ∀ i, w i ≠ 0)
    (hmem : ∀ t : Fin (n + 1), wordVec (fun i => (r i : ℂ) ^ t.val * w i) n ∈
      LinearMap.range L.mulVecLin) : n + 1 ≤ L.rank := by
  let v : Fin (n + 1) → LinearMap.range L.mulVecLin := fun t => ⟨_, hmem t⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (LinearMap.range L.mulVecLin).subtype
      (orbit_word_independent n hp hlt hw)
  have hh := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact hh

end QuantumCommon
