import SpinMultiplicity

noncomputable section
namespace SpinGrouped
open Matrix BlockDiagMemory QuantumCommon GroupScales Real Finset
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 700000

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  {p L κ ε β C d : ℝ} {n m : ℕ}

def factor (β C d : ℝ) := C * exp (-β*d)

theorem absorb (hn : 1 ≤ (n:ℝ)) (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d) :
    ((n:ℝ)+1)^2 * (((n:ℝ)+1)^2 * (((n:ℝ)+1)^2 * factor β C d)) =
      slack n d β C 6 ∧ slack n d β C 6 ≤ 1/4 := by
  constructor
  · unfold factor slack
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,rpow_natCast]
    ring
  have h := scale_exp_bound hn hc hb hC hd
  rw [neg_zero,rpow_zero,mul_one] at h
  apply h.trans
  rw [div_le_iff₀ (by positivity),gapFactor]
  linarith [min_le_left (1:ℝ) κ]

theorem count_bound (u : I ↪ spinSpace n) :
    (Fintype.card I : ℝ) ≤ ((n:ℝ)+1)^2 := by
  have h := Fintype.card_le_of_injective u u.injective
  rw [spin_space_card] at h
  have e := h.trans (Nat.mul_le_mul (show n/2+1 ≤ n+1 by omega)
    (show n+1-n/2 ≤ n+1 by omega))
  rw [sq]
  exact_mod_cast e

theorem count_groups {M : B → ℕ} {G : B → Type} [∀ x, Fintype (G x)]
    (u : (Σ x, Columns M G x) ↪ spinSpace n) :
    (∑ x, (M x : ℝ)) ≤ ((n:ℝ)+1)^2 := by
  apply le_trans _ (count_bound u)
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  simp [Columns]

def share (β C d : ℝ) (l : ℕ) := (l:ℝ) * factor β C d

theorem share_bound {M : B → ℕ} {G : B → Type} [∀ x, Fintype (G x)]
    (u : (Σ x, Columns M G x) ↪ spinSpace n)
    (hn : 1 ≤ (n:ℝ)) (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d) :
    ∑ x, share β C d (M x) ≤ 1/4 := by
  obtain ⟨eq,sm⟩ := absorb hn hc hb hC hd
  have f : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  have h : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by linarith)
  unfold share
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (count_groups u) f).trans
  rw [← eq] at sm
  exact (le_mul_of_one_le_left (by positivity) h).trans
    ((le_mul_of_one_le_left (by positivity) h).trans sm)

theorem scaled_matches {M t : ℕ} {w : Fin M → ℝ} {e : ℤ → spinSpace m} (hC : 0 ≤ C)
    (hi : Set.InjOn e (spanSet M t))
    (h : ∀ (i : Fin M) (x : ℤ), |x - (i.val:ℤ)| < (t:ℤ) →
      w i ≤ factor β C d * weight p (e x)) :
    Matches p (share β C d M) t w e := by
  have f : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  exact ⟨hi,_,f,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) f,h⟩

def SmallCells (p β C d : ℝ) (u : I ↪ spinSpace n) (a : I → spinSpace m)
    (R : I → J → ℂ) : Prop :=
  ∀ i j, ‖R i j‖ ≤ factor β C d ∧
    exp (rate p (a i) - rate p (u i)) * ‖R i j‖ ≤ factor β C d

theorem cell_sum {u : I ↪ spinSpace n} {a : I → spinSpace m}
    {R : I → J → ℂ} (v : J ↪ spinSpace n)
    (hn : 1 ≤ (n:ℝ)) (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (h : SmallCells p β C d u a R) (i : I) :
    ∑ j, ‖R i j‖ ≤ slack n d β C 6 := by
  have h₀ : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by linarith)
  have f : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  refine (sum_le_sum (fun j _ => (h i j).1)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← (absorb hn hc hb hC hd).1]
  exact (mul_le_mul_of_nonneg_right (count_bound v) f).trans
    ((le_mul_of_one_le_left (by positivity) h₀).trans (le_mul_of_one_le_left (by positivity) h₀))

theorem cell_weight {u : I ↪ spinSpace n} {a : I → spinSpace m}
    {R : I → J → ℂ} {z : ℝ} (v : J ↪ spinSpace n)
    (hp : 0 < p) (hp' : p < 1/2) (hn : 1 ≤ (n:ℝ)) (hm : 0 < m) (hmn : m ≤ n)
    (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (h : SmallCells p β C d u a R) (hz : z ≤ 1/4)
    (ht : ∀ x, rate p x ≤ (n:ℝ)*L + 4*log ((n:ℝ)+1) → x ∈ Set.range u)
    (hl : exp (-(n:ℝ)*L) ≤ 1/2) :
    Admissible p (exp (-(n:ℝ)*L)) z u a (fun i => ∑ j, ‖R i j‖) := by
  have f : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  have np : 0 < n := by omega
  obtain ⟨eq,sm⟩ := absorb hn hc hb hC hd
  refine ⟨standard_cutoff hp hp' np ht, ((n:ℝ)+1)^2 * (((n:ℝ)+1)^2 * factor β C d),
    by positivity,?_,fun i => weighted_ratio hp hp' np hm (by positivity) ?_⟩
  · have val := (mul_le_mul_of_nonneg_right (count_bound u)
      (show 0 ≤ ((n:ℝ)+1)^2 * (((n:ℝ)+1)^2 * factor β C d) by positivity)).trans_eq eq
    linarith
  rw [mul_assoc,mul_sum]
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) _
  · refine (sum_le_sum (fun j _ => (h i j).2)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count_bound v) f
  · positivity
  · positivity

end SpinGrouped
