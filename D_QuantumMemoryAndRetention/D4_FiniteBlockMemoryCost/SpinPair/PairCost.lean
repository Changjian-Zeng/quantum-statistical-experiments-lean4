import PairMerge
noncomputable section
namespace SpinPair

open Real Matrix QuantumCommon SpinGrouped GroupScales PairedDelivery
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  {n m : ℕ} {κ β C ε d p q c s : ℝ}
  {u : I ↪ spinSpace n} {v : J ↪ spinSpace n}
  {a : I → spinSpace m} {b : J → spinSpace m} {R : I → J → ℂ}

theorem share_cap {M : B → ℕ} {G : B → Type} [∀ x, Fintype (G x)]
    (u : (Σ x, Columns M G x) ↪ spinSpace n)
    (hn : 1 ≤ (n:ℝ)) (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d) :
    ∑ x, 3*share β C d (M x) ≤ 3*slack n d β C 6 := by
  have h : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by linarith)
  have f : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  rw [← Finset.mul_sum,← (absorb hn hc hb hC hd).1]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold share
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (count_groups u) f).trans
    ((le_mul_of_one_le_left (by positivity) h).trans
      (le_mul_of_one_le_left (by positivity) h))

theorem extra_cap (v : J ↪ spinSpace n)
    (hp : 0 < p) (hp' : p < 1/2) (hn : 1 ≤ (n:ℝ)) (hm : 0 < m) (hmn : m ≤ n)
    (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (h : SmallCells p β C d u a R) (A : Spin m) (hA : Aᴴ * A = 1) :
    extra (vector A ∘ a) (weight p ∘ u) (fun i => ∑ j, ‖R i j‖) ≤
      allocation p (slack n d β C 6) A := by
  have f : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  have h₀ : 0 < n := hm.trans_le hmn
  let t := ((n:ℝ)+1)^2 * (((n:ℝ)+1)^2 * factor β C d)
  have pt : 0 ≤ t := by unfold t; positivity
  have val := (mul_le_mul_of_nonneg_right (count_bound u) pt).trans_eq (absorb hn hc hb hC hd).1
  apply le_trans _ (alloc_mono hp hp' hA val)
  apply extra_le hp hp' A a pt
  intro i
  apply weighted_ratio hp hp' h₀ hm (by positivity)
  rw [mul_assoc,Finset.mul_sum]
  unfold t
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) _
  · refine (Finset.sum_le_sum (fun j _ => (h i j).2)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count_bound v) f
  · positivity
  · positivity

theorem remote {X : I → J → ℂ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2) (hu : c^2+s^2=1)
    (hn : 1 ≤ (n:ℝ)) (hm : 0 < m) (hmn : m ≤ n)
    (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (l : SmallCells p β C d u a R) (r : SmallCells q β C d v b (fun j i => R i j))
    (e : ∀ i j, X i j = R i j * spinTurn c s m (a i) (b j)) :
    Delivered p q c s m (weight p ∘ u) (weight q ∘ v) X
      (slack n d β C 6) (slack n d β C 6) (slack n d β C 6) := by
  have f : (1 : Spin m)ᴴ * 1 = 1 := by simp
  have g := spin_turn_unit m hu
  have cr (i : I) (j : J) : X i j =
      R i j * ⟪(vector (1 : Spin m) ∘ a) i,(vector (spinTurn c s m) ∘ b) j⟫_ℂ := by
    simpa only [Function.comp_apply,vector_inner,conjTranspose_one,Matrix.one_mul] using e i j
  obtain ⟨A,B,_,_,_,cross,k,left,right,o₁,o₂⟩ := FarCells.far_cells
    (fun i => (vector_orthonormal f).norm_eq_one (a i))
    (fun j => (vector_orthonormal g).norm_eq_one (b j)) cr
    (cell_sum v hn hc hb hC hd l) (cell_sum u hn hc hb hC hd r)
  refine ⟨_,inferInstance,_,_,left,right,cross,k,?_,?_⟩
  · unfold GramPreparation.columnOutput
    simp_rw [o₁]
    exact extra_cap v hp hp' hn hm hmn hc hb hC hd l _ f
  unfold GramPreparation.columnOutput
  simp_rw [o₂]
  exact extra_cap u hq hq' hn hm hmn hc hb hC hd r _ g

end SpinPair
