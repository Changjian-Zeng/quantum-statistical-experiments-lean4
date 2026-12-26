import PairCluster
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

theorem ordered_equal_three {x y z a b c : ℝ} (h : x+y+z = a+b+c)
    (k : x*y+y*z+z*x = a*b+b*c+c*a) (l : x*y*z = a*b*c)
    (hx : y ≤ x) (hy : z ≤ y) (ha : b ≤ a) (hb : c ≤ b) :
    x = a ∧ y = b ∧ z = c := by
  have q (t : ℝ) : (t-x)*(t-y)*(t-z) = (t-a)*(t-b)*(t-c) := by
    linear_combination -t^2*h + t*k - l
  have ax : a ≤ x := by
    by_contra! e
    exact (mul_pos (mul_pos (sub_pos.mpr e) (sub_pos.mpr (hx.trans_lt e)))
      (sub_pos.mpr ((hy.trans hx).trans_lt e))).ne' (by simpa using q a)
  have xa : x ≤ a := by
    by_contra! e
    exact (mul_pos (mul_pos (sub_pos.mpr e) (sub_pos.mpr (ha.trans_lt e)))
      (sub_pos.mpr ((hb.trans ha).trans_lt e))).ne' (by simpa using (q x).symm)
  have cz : c ≤ z := by
    by_contra! e
    exact (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (e.trans_le (hb.trans ha))) (sub_neg.mpr (e.trans_le hb)))
      (sub_neg.mpr e)).ne (by simpa using (q z).symm)
  have zc : z ≤ c := by
    by_contra! e
    exact (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (e.trans_le (hy.trans hx))) (sub_neg.mpr (e.trans_le hy)))
      (sub_neg.mpr e)).ne (by simpa using q c)
  exact ⟨le_antisymm xa ax, by linarith,le_antisymm zc cz⟩

variable {m : ℕ} {A B : Mat m} {X : Mat 3} {b : Fin 3 → ℝ}

theorem constant_three (p : Support A B X b)
    (e : b (rankIndex 3 0) = b (rankIndex 3 1)) (e' : b (rankIndex 3 2) = b (rankIndex 3 0))
    (j : ℕ) : atoms p j = atoms p 0 := by
  let σ := rankIndex 3
  obtain ⟨a,c,d,f,g,h⟩ := matrix_cluster p σ e
  let u := fun (j : ℕ) (i : Fin 3) => atoms p j (σ i)
  have eq : b (σ 2) = b (σ 0) := e'
  have t (k : ℕ) : u k 0 + u k 1 + u k 2 = a + c := by
    have l := h.tr k
    rw [eq] at l
    apply mul_left_cancel₀ (pow_pos h.pv k).ne'
    unfold u
    linear_combination l
  have s (k : ℕ) : u k 0*u k 1 + u k 1*u k 2 + u k 2*u k 0 = d + f := by
    have l := h.sc k
    rw [eq] at l
    apply mul_left_cancel₀ (pow_pos (pow_pos h.pv k) 2).ne'
    unfold u
    linear_combination l
  have m₁ (k : ℕ) : u k 1 ≤ u k 0 := by
    have l := ordered_weight p k (show (0 : Fin 3) ≤ 1 by decide)
    rw [← e] at l
    exact le_of_mul_le_mul_left l (pow_pos h.pv k)
  have m₂ (k : ℕ) : u k 2 ≤ u k 1 := by
    have l := ordered_weight p k (show (1 : Fin 3) ≤ 2 by decide)
    rw [← e, e'] at l
    exact le_of_mul_le_mul_left l (pow_pos h.pv k)
  have q := ordered_equal_three ((t j).trans (t 0).symm) ((s j).trans (s 0).symm)
    ((h.dt j).trans (h.dt 0).symm) (m₁ j) (m₂ j) (m₁ 0) (m₂ 0)
  funext i
  obtain ⟨k,rfl⟩ := σ.surjective i
  fin_cases k
  · exact q.1
  · exact q.2.1
  · exact q.2.2

theorem ordered_repeated_germ (p : Support A B X b)
    (h : Antitone (b ∘ rankIndex 3)) (rep : ¬ Function.Injective b) :
    MomentGerm p := by
  have L : b (rankIndex 3 1) ≤ b (rankIndex 3 0) := h (by decide : (0:Fin 3) ≤ 1)
  have R : b (rankIndex 3 2) ≤ b (rankIndex 3 1) := h (by decide : (1:Fin 3) ≤ 2)
  rcases (R.trans L).eq_or_lt with e|lt
  · have a := le_antisymm (e.symm.le.trans R) L
    exact (constant_germ p (constant_three p a e)).1
  refine repeated_germ p lt ?_
  rcases L.eq_or_lt with e|a
  · exact Or.inl e.symm
  rcases R.eq_or_lt with e|c
  · exact Or.inr e.symm
  exfalso
  apply rep
  have m : StrictAnti (b ∘ rankIndex 3) := by
    intro i j l
    fin_cases i <;> fin_cases j <;> first | exact a | exact c | exact lt | exact False.elim (by revert l; decide)
  intro i j e
  obtain ⟨k,rfl⟩ := (rankIndex 3).surjective i
  obtain ⟨l,rfl⟩ := (rankIndex 3).surjective j
  exact congrArg (rankIndex 3) (m.injective e)

theorem rebase_repeated_germ (p : Support A B X b) (rep : ¬ Function.Injective b) :
    ∃ (Y : Mat 3) (c : Fin 3 → ℝ) (s : Support A B Y c), divergence s = divergence p ∧
      (Commute Y (diagReal c) ↔ Commute X (diagReal b)) ∧ MomentGerm s := by
  obtain ⟨σ,hσ⟩ := rank_reorder b
  refine ⟨_,_,p.rebase σ, rebase_divergence p σ, rebase_commute X b σ,
    ordered_repeated_germ (p.rebase σ) hσ ?_⟩
  intro inj
  apply rep
  intro i j h
  obtain ⟨k,rfl⟩ := σ.surjective i
  obtain ⟨l,rfl⟩ := σ.surjective j
  exact congrArg σ (inj h)

end SpectralPairs