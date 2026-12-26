import QuantumSpectral.Window

/-! Supermultiplicativity of the overlap of two weighted product laws. -/
noncomputable section
namespace QuantumSpectral

variable {I : Type} [Fintype I]

def mass (x y : I → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => min a b
  | n+1, a, b => ∑ i, mass x y n (a*x i) (b*y i)

def curve (x y : I → ℝ) (u v : ℝ) (n : ℕ) : ℝ :=
  mass x y n (scale u n) (scale v n)

variable {x y : I → ℝ}

theorem mass_nonnegative (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mass x y n a b := by
  induction n generalizing a b with
  | zero => exact le_min ha hb
  | succ n ih =>
    rw [mass]
    exact Finset.sum_nonneg fun i _ => ih (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem min_mass (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (n : ℕ) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min a b * mass x y n c d ≤ mass x y n (a*c) (b*d) := by
  induction n generalizing c d with
  | zero =>
    rw [mass, mass]
    exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hc hd) ha)
      (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hc hd) hb)
  | succ n ih =>
    rw [mass, mass, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc a, mul_assoc b]
    exact ih (mul_nonneg hc (hx i)) (mul_nonneg hd (hy i))

theorem mass_product (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (m n : ℕ) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mass x y m a b * mass x y n c d ≤ mass x y (m+n) (a*c) (b*d) := by
  induction m generalizing a b with
  | zero =>
    rw [zero_add, mass]
    exact min_mass hx hy n ha hb hc hd
  | succ m ih =>
    rw [Nat.succ_add, mass, mass, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_right_comm a c, mul_right_comm b d]
    exact ih (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem vanish (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (zero : a = 0 ∨ b = 0) :
    mass x y n a b = 0 := by
  induction n generalizing a b with
  | zero =>
    rw [mass]
    rcases zero with rfl | rfl
    · exact min_eq_left hb
    · exact min_eq_right ha
  | succ n ih =>
    rw [mass]
    refine Finset.sum_eq_zero fun i _ => ih (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)) ?_
    exact zero.imp (fun h => by rw [h,zero_mul]) (fun h => by rw [h,zero_mul])

private theorem product_scale (w : ℝ) (m n : ℕ) : scale w m * scale w n = scale w (m+n) := by
  rw [scale, scale, scale, ← Real.exp_add, Nat.cast_add, add_mul]

theorem curve_spec (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (u v : ℝ) :
    let c := curve x y u v
    c 0 = 1 ∧ (∀ n, 0 ≤ c n) ∧ (∀ m n, c m * c n ≤ c (m+n)) ∧
      (c 1 = 0 → ∀ n, 0 < n → c n = 0) := by
  dsimp only
  refine ⟨?_, fun n => mass_nonnegative hx hy n (scale_pos u n).le (scale_pos v n).le, ?_, ?_⟩
  · simp [curve, mass, scale]
  · intro m n
    unfold curve
    rw [← product_scale u, ← product_scale v]
    exact mass_product hx hy m n (scale_pos _ _).le (scale_pos _ _).le
      (scale_pos _ _).le (scale_pos _ _).le
  · intro first n hn
    have disjoint (i : I) : x i = 0 ∨ y i = 0 := by
      change mass x y 1 (scale u 1) (scale v 1) = 0 at first
      rw [mass] at first
      have pos (j : I) (_ : j ∈ Finset.univ) :
          0 ≤ mass x y 0 (scale u 1 * x j) (scale v 1 * y j) :=
        le_min (mul_nonneg (scale_pos _ _).le (hx j)) (mul_nonneg (scale_pos _ _).le (hy j))
      have hi := (Finset.single_le_sum pos (Finset.mem_univ i)).trans_eq first
      rw [mass, min_le_iff] at hi
      rcases hi with left | right
      · exact Or.inl (le_antisymm (nonpos_of_mul_nonpos_right left (scale_pos _ _)) (hx i))
      · exact Or.inr (le_antisymm (nonpos_of_mul_nonpos_right right (scale_pos _ _)) (hy i))
    cases n with
    | zero => omega
    | succ n =>
      rw [curve, mass]
      refine Finset.sum_eq_zero fun i _ => vanish hx hy n
        (mul_nonneg (scale_pos _ _).le (hx i)) (mul_nonneg (scale_pos _ _).le (hy i)) ?_
      exact (disjoint i).imp (fun h => by rw [h,mul_zero]) (fun h => by rw [h,mul_zero])

end QuantumSpectral
