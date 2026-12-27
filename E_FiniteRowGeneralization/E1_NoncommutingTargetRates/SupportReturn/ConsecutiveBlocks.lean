import QuantumCommon.Reuse
import Mathlib.Algebra.Order.Floor.Semifield

/-! Adjacent feasible blocks and explicit thresholds for integer and
rational rates. The same feasibility relation is used at every length. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {F : ℕ → ℕ → Prop} {a b n : ℕ}

/-- Write a large multiplier as a sum of copies of two adjacent multipliers. -/
theorem proportional_blocks_of_consecutive (hs : BlockStable F) (hn : 0 < n)
    (h : F (n*b) (n*a)) (g : F ((n+1)*b) ((n+1)*a)) :
    ∀ k ≥ n*(n-1), F (k*b) (k*a) := by
  intro k hk
  have hd : k%n ≤ k/n := by
    have hl : n-1 ≤ k/n := (Nat.le_div_iff_mul_le hn).mpr (by rwa [Nat.mul_comm])
    exact (Nat.le_sub_one_of_lt (Nat.mod_lt k hn)).trans hl
  have he : n*(k/n-k%n) + (n+1)*(k%n) = k := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul,← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.mul_le_mul_left _ hd),Nat.add_comm,Nat.mod_add_div]
  have eq (s : ℕ) : n*s*(k/n-k%n) + (n+1)*s*(k%n) = k*s := by
    rw [Nat.mul_right_comm n s,Nat.mul_right_comm (n+1) s,← Nat.add_mul,he]
  have v := hs.add (repeat_block hs h (k/n-k%n)) (repeat_block hs g (k%n))
  rwa [eq b,eq a] at v

/-- At lengths divisible by the denominator, two adjacent multipliers suffice. -/
theorem proportional_blocks_iff_consecutive (hs : BlockStable F) (a b : ℕ) :
    (∃ N : ℕ, ∀ k ≥ N, F (k*b) (k*a)) ↔
    ∃ n : ℕ, 0 < n ∧ F (n*b) (n*a) ∧ F ((n+1)*b) ((n+1)*a) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+1,Nat.succ_pos _,h _ (by omega),h _ (by omega)⟩
  · rintro ⟨n,hn,h,g⟩
    exact ⟨n*(n-1),proportional_blocks_of_consecutive hs hn h g⟩

theorem equal_blocks_of_consecutive (hs : BlockStable F) (hn : 0 < n)
    (h : F n n) (g : F (n+1) (n+1)) : ∀ m ≥ n^2, F m m := by
  have t := proportional_blocks_of_consecutive (a := 1) (b := 1) hs hn
    (by simpa using h) (by simpa using g)
  simp only [Nat.mul_one] at t
  intro m hm
  rw [pow_two] at hm
  exact t m ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans hm)

theorem eventual_one_iff_consecutive (hs : BlockStable F) :
    EventuallyFloor F 1 ↔ ∃ n : ℕ, 0 < n ∧ F n n ∧ F (n+1) (n+1) := by
  simpa only [EventuallyFloor,one_mul,Nat.floor_natCast,Nat.mul_one] using
    proportional_blocks_iff_consecutive hs 1 1

private theorem ratio_floor_parts (a k j : ℕ) (hb : 0 < b) :
    ⌊(a:ℝ) / b * ↑(k*b+j)⌋₊ = k*a + a*j/b := by
  rw [div_mul_eq_mul_div,← Nat.cast_mul,Nat.floor_div_eq_div,
    Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm a k,Nat.mul_comm (k*a) b,Nat.mul_add_div hb]

/-- One block for each remainder covers the rounded outputs at arbitrary
input lengths. The case of remainder zero supplies the first multiplier. -/
theorem ratio_blocks_of_consecutive (hs : BlockStable F) (hb : 0 < b) (hn : 0 < n)
    (h : ∀ j < b, F (n*b+j) (n*a+a*j/b)) (g : F ((n+1)*b) ((n+1)*a)) :
    ∀ m ≥ n^2*b, F m ⌊(a:ℝ) / b * m⌋₊ := by
  intro m hm
  have hv := (Nat.le_div_iff_mul_le hb).mpr hm
  have he : n*(n-1)+n = n^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,pow_two]
  rw [← he] at hv
  have h0 : F (n*b) (n*a) := by simpa using h 0 hb
  have t := proportional_blocks_of_consecutive hs hn h0 g (m/b-n) (by omega)
  have q := hs.add t (h (m%b) (Nat.mod_lt m hb))
  have hk : m/b-n+n = m/b := Nat.sub_add_cancel (by omega)
  rw [← Nat.add_assoc,← Nat.add_mul,hk,← Nat.add_assoc,← Nat.add_mul,hk] at q
  rw [← Nat.div_add_mod m b,Nat.mul_comm b (m/b),ratio_floor_parts a _ _ hb]
  exact q

/-- A finite test for eventual floor feasibility at any rational rate.
The numerator and denominator need not be relatively prime. -/
theorem eventual_ratio_iff_consecutive (hs : BlockStable F) (a : ℕ) (hb : 0 < b) :
    EventuallyFloor F ((a:ℝ)/b) ↔
    ∃ n : ℕ, 0 < n ∧ (∀ j < b, F (n*b+j) (n*a+a*j/b)) ∧
      F ((n+1)*b) ((n+1)*a) := by
  constructor
  · rintro ⟨N,v⟩
    have t (k j : ℕ) (hk : N ≤ k) : F (k*b+j) (k*a+a*j/b) := by
      have u := v (k*b+j) (le_trans (hk.trans (Nat.le_mul_of_pos_right k hb))
        (Nat.le_add_right _ _))
      rwa [ratio_floor_parts a k j hb] at u
    refine ⟨N+1,Nat.succ_pos _,fun j _ => t _ j (by omega),?_⟩
    simpa using t (N+1+1) 0 (by omega)
  · rintro ⟨n,hn,h,g⟩
    exact ⟨n^2*b,ratio_blocks_of_consecutive hs hb hn h g⟩

variable {ι I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] {X : ι → Matrix I I ℂ} {Y : ι → Matrix J J ℂ}
    {K : ι → Matrix L L ℂ}

theorem plain_equal_blocks_of_consecutive (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hn : 0 < n)
    (h : plainBlocks X Y n n) (g : plainBlocks X Y (n+1) (n+1)) :
    ∀ m ≥ n^2, plainBlocks X Y m m :=
  equal_blocks_of_consecutive
    (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)) hn h g

theorem fixed_equal_blocks_of_consecutive (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hn : 0 < n)
    (h : fixedBlocks X Y K n n) (g : fixedBlocks X Y K (n+1) (n+1)) :
    ∀ m ≥ n^2, fixedBlocks X Y K m m :=
  equal_blocks_of_consecutive
    (fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)) hn h g

theorem plain_one_iff_consecutive (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    EventuallyFloor (plainBlocks X Y) 1 ↔
    ∃ n : ℕ, 0 < n ∧ plainBlocks X Y n n ∧ plainBlocks X Y (n+1) (n+1) :=
  eventual_one_iff_consecutive (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))

/-- Both witnesses and every longer conversion reuse the very same register. -/
theorem fixed_one_iff_consecutive (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    EventuallyFloor (fixedBlocks X Y K) 1 ↔
    ∃ n : ℕ, 0 < n ∧ fixedBlocks X Y K n n ∧ fixedBlocks X Y K (n+1) (n+1) :=
  eventual_one_iff_consecutive (fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2))

end QuantumCommon
