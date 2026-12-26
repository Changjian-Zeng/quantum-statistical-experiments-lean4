import Tables

noncomputable section
namespace GroupDifference
open Finset

variable {m n : ℕ}

def pad (R : Fin m → Fin n → ℝ) (u v : ℕ) : ℝ :=
  if hu : u < m then if hv : v < n then R ⟨u,hu⟩ ⟨v,hv⟩ else 0 else 0

theorem pad_in (R : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    pad R i j = R i j := by
  simp [pad,i.isLt,j.isLt]

theorem pad_row (R : Fin m → Fin n → ℝ) (v : ℕ) : pad R m v = 0 := by simp [pad]

theorem pad_column (R : Fin m → Fin n → ℝ) (u : ℕ) : pad R u n = 0 := by simp [pad]

def mixed (R : Fin m → Fin n → ℝ) (u : Fin m) (v : Fin n) : ℝ :=
  pad R u v - pad R (u.val+1) v - pad R u (v.val+1) + pad R (u.val+1) (v.val+1)

theorem finite_difference (f : ℕ → ℝ) (k : ℕ) :
    ∑ x : Fin k, (f x - f (x.val+1)) = f 0 - f k := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f x - f (x + 1))]
  exact sum_range_sub' f k

theorem suffix (f : ℕ → ℝ) (e : f m = 0) (i : Fin m) :
    ∑ u : Fin m, (if i ≤ u then f u - f (u.val+1) else 0) = f i := by
  let g := fun k => f (max i.val k)
  have h (u : Fin m) :
      (if i ≤ u then f u - f (u.val+1) else 0) = g u - g (u.val+1) := by
    by_cases b : i ≤ u
    · have b' : i.val ≤ u.val := b
      simp [b,g,max_eq_right (Nat.le_succ_of_le b')]
    · have b' : u.val < i.val := lt_of_not_ge b
      simp [b,g,max_eq_left b'.le,max_eq_left (Nat.succ_le_of_lt b')]
  simp_rw [h]
  rw [finite_difference]
  simp [g,e]

def piece (R : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) (z : Fin m × Fin n) :=
  if i ≤ z.1 then if j ≤ z.2 then mixed R z.1 z.2 else 0 else 0

theorem sum_piece (R : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    ∑ z, piece R i j z = R i j := by
  have h (u : Fin m) : ∑ v : Fin n, piece R i j (u,v) =
      if i ≤ u then pad R u j - pad R (u.val+1) j else 0 := by
    by_cases b : i ≤ u
    · simp only [piece,ite_eq_left b]
      let f := fun k => pad R u k - pad R (u.val+1) k
      have e : f n = 0 := by simp [f,pad_column]
      have g (v : Fin n) : mixed R u v = f v - f (v.val+1) := by
        unfold mixed f
        ring
      simp_rw [g]
      exact suffix f e j
    · simp [piece,b]
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  exact (suffix (fun k => pad R k j) (pad_row R j) i).trans (pad_in R i j)

theorem piece_antitone {R : Fin m → Fin n → ℝ} (d : ∀ u v, 0 ≤ mixed R u v)
    {i i' : Fin m} {j j' : Fin n} (l : i ≤ i') (r : j ≤ j') : R i' j' ≤ R i j := by
  rw [← sum_piece R i' j',← sum_piece R i j]
  refine sum_le_sum fun z _ => ?_
  unfold piece
  split_ifs <;> first | exact le_rfl | exact d _ _ | order

end GroupDifference
