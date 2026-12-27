import CompactReadings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace StateMixtures
open scoped ENNReal

/-- A block set contains the ratios of the available positive input lengths. -/
def slopes (P : ℕ → ℕ → Prop) : Set ℝ :=
  {z | ∃ n m, 0 < n ∧ P n m ∧ z = (m:ℝ) / n}

theorem gain_block (P : ℕ → ℕ → Prop)
    (drop : ∀ n m d, P n m → d ≤ m → P n d) :
    1 < sSup (ENNReal.ofReal '' slopes P) ↔ ∃ n, 0 < n ∧ P n (n+1) := by
  rw [one_lt_real_sup_witness]
  constructor
  · rintro ⟨_,⟨n,m,hn,h,rfl⟩,hlt⟩
    have t := (one_lt_div (by exact_mod_cast hn : (0:ℝ) < n)).mp hlt
    exact ⟨n,hn,drop n m _ h (by exact_mod_cast t : n < m)⟩
  rintro ⟨n,hn,h⟩
  refine ⟨_,⟨n,n+1,hn,h,rfl⟩,?_⟩
  apply (one_lt_div (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  exact_mod_cast Nat.lt_succ_self n

theorem strict_repair {n b t l v : ℕ} (hn : 0 < n) (hv : v = l+t+1)
    (h : (l:ℝ) / (l+1) < (b:ℝ) / n) :
    n*l + b*t < b*v := by
  have hs := (div_lt_div_iff₀ (by positivity : (0:ℝ) < l+1)
    (by exact_mod_cast hn : (0:ℝ) < n)).mp h
  have ht : l*n < b*(l+1) := by exact_mod_cast hs
  rw [hv]
  nlinarith

/-- Every exact unit step yields equal blocks at all large lengths. -/
theorem large_blocks (P : ℕ → ℕ → Prop)
    (repeatBlock : ∀ n m k, P n m → P (k*n) (k*m))
    (discard : ∀ n m a b, P n m → n ≤ a → b ≤ m → P a b)
    {s : ℕ} (hs : 0 < s) (h : P s (s+1)) :
    ∀ n ≥ s*s, P n n := by
  intro n hn
  have ht : s ≤ n/s := (Nat.le_div_iff_mul_le hs).mpr hn
  have hm := Nat.mod_lt n hs
  have he := Nat.mod_add_div n s
  apply discard _ _ _ _ (repeatBlock s (s+1) (n/s) h)
  · exact Nat.div_mul_le_self _ _
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (n/s) s]
  omega

/-- Two consecutive equal blocks suffice. No cancellation is needed. -/
theorem consecutive_iff (P : ℕ → Prop)
    (add : ∀ a b, P a → P b → P (a+b)) :
    (∃ N, ∀ n ≥ N, P n) ↔ ∃ s, 0 < s ∧ P s ∧ P (s+1) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+1,by omega,h _ (by omega),h _ (by omega)⟩
  rintro ⟨s,hs,h,k⟩
  have base (d : ℕ) : P ((d+1)*s) := by
    induction d with
    | zero => simpa using h
    | succ d ih => rw [Nat.add_mul,one_mul]; exact add _ _ ih h
  have pair (u d : ℕ) : P ((u+1)*s+d*(s+1)) := by
    induction d with
    | zero => simpa using base u
    | succ d ih =>
      rw [Nat.succ_mul d (s+1),← Nat.add_assoc]
      exact add _ _ ih k
  refine ⟨s*s,fun n hn => ?_⟩
  have hq := (Nat.le_div_iff_mul_le hs).mpr hn
  have hm := Nat.mod_lt n hs
  have he := Nat.mod_add_div n s
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show n%s+1 ≤ n/s by omega)
  have e : (u+1)*s+n%s*(s+1) = n := by
    rw [hu] at he
    nlinarith
  exact e ▸ pair u (n%s)

/-- Connect a compact family of evaluations to the unit step block test. -/
theorem compact_block_iff {E D K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty E] (x : E → K → ℝ≥0∞) (y : D → K → ℝ≥0∞)
    (cx : ∀ e, Continuous (x e)) (cy : ∀ d, Continuous (y d))
    (dir : Directed (· ≤ ·) x)
    (pos : ∀ k, ∃ e, 0 < x e k) (fin : ∀ d k, y d k ≠ ⊤)
    (P : E → D → ℕ → ℕ → Prop)
    (drop : ∀ e d n m u, P e d n m → u ≤ m → P e d n u)
    (hr : ∀ e d a, a ≤ sSup (ENNReal.ofReal '' slopes (P e d)) ↔
      ∀ k, a * y d k ≤ x e k)
    (hy : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ ∀ k, c * y d k ≤ y d' k) :
    (∀ k, (⨆ d, y d k) ≤ ⨆ e, x e k) ↔ ∀ d, ∃ e n, 0 < n ∧ P e d n (n+1) := by
  let r := fun e d => sSup (ENNReal.ofReal '' slopes (P e d))
  have g : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ ∀ e, c * r e d' ≤ r e d := by
    intro d
    obtain ⟨d',c,hc,t⟩ := hy d
    refine ⟨d',c,hc,fun e => (hr e d _).mpr fun k => ?_⟩
    rw [mul_comm c,mul_assoc]
    exact (mul_le_mul_right (t k) _).trans ((hr e d' _).mp le_rfl k)
  have f := limit_comparison x y cx cy dir pos fin r hr 1
  simp only [one_mul] at f
  rw [← f,nested_one_iff (nested_gain_of_pointwise g)]
  exact forall_congr' fun d => exists_congr fun e => gain_block _ (drop e d)

end StateMixtures
