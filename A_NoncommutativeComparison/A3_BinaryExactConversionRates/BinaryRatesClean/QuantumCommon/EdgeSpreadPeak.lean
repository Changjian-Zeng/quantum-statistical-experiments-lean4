import QuantumCommon.Weight

namespace QuantumCommon
open Finset
variable {ι : Type} [Fintype ι] {w d : ι → ℝ} {f : ℕ → ℝ → ℝ}

theorem spread_bound (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {n : ℕ} {M : ℝ} (hu : ∀ t, f n t ≤ M) (k : ℕ) (t : ℝ) : f (n+k) t ≤ M := by
  induction k generalizing t with
  | zero => exact hu t
  | succ k ih =>
    rw [← Nat.add_assoc,he]
    calc
      _ ≤ ∑ i, w i*M := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _) (hw i))
      _ = _ := by rw [← sum_mul,hs,one_mul]

theorem spread_drop (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {n : ℕ} {M a : ℝ} (hu : ∀ t, f n t ≤ M) (i : ι) (ha : 0 ≤ a) (hi : a ≤ w i)
    (k : ℕ) (t : ℝ) : a^k * (M - f n (t + k*d i)) ≤ M - f (n+k) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,he,Nat.cast_succ,pow_succ',mul_assoc,
      show t + ((k:ℝ)+1)*d i = t+d i+k*d i by ring]
    have hb := spread_bound hw hs he hu k
    calc
      _ ≤ a * (M - f (n+k) (t+d i)) := mul_le_mul_of_nonneg_left (ih _) ha
      _ ≤ w i * (M - f (n+k) (t+d i)) :=
        mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (hb _))
      _ ≤ ∑ j, w j * (M - f (n+k) (t+d j)) :=
        single_le_sum (f := fun j => w j * (M - f (n+k) (t+d j)))
          (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hb _))) (mem_univ i)
      _ = _ := by simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]

theorem spread_near (f : ℕ → ℝ → ℝ) (hb : ∀ t, f 0 t ≤ 1)
    {c : ℝ} (hl : ∀ (n : ℕ) (M : ℝ), (∀ t, f n t ≤ M) → c ≤ M) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n M t, c ≤ M ∧ (∀ u, f n u ≤ M) ∧ M - f (n+r) t < δ := by
  let S : Set ℝ := {M | ∃ n, ∀ t, f n t ≤ M}
  have hne : S.Nonempty := ⟨1,0,hb⟩
  have hlow : c ∈ lowerBounds S := by
    rintro _ ⟨n,h⟩
    exact hl n _ h
  obtain ⟨M,hM,hm⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hδ)
  have hm' := hlow hM
  obtain ⟨n,hu⟩ := hM
  refine ⟨n,M,?_⟩
  by_contra! h
  have hS : M - δ ∈ S := ⟨n+r,fun t => by linarith only [h t hm' hu]⟩
  linarith only [csInf_le (show BddBelow S from ⟨c,hlow⟩) hS,hm]

end QuantumCommon
