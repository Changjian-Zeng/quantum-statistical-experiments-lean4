import QuantumSpectral.StrongGlue
import QuantumSpectral.StrongValue

namespace QuantumSpectral

variable {m : ℕ} {S T : Set (Space m)} {r a : ℝ}

/-- The finitely many remainders change the uniform lower bound by a positive factor. -/
theorem strong_fill_lengths (hs : StateFamily S) (ht : StateFamily T)
    {M : ℕ} (hm : 0 < M) {c : ℝ} (hc : 0 < c)
    (h : ∀ l : ℕ, StrongFeasible S T (M*l) r (c*Real.exp (-((M*l:ℕ):ℝ)*a))) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, StrongFeasible S T N r (b*Real.exp (-(N:ℝ)*a)) := by
  have _ : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  let u (d : Fin M) := bestSuccess S T d.val r / Real.exp (-(d.val:ℝ)*a)
  obtain ⟨d,_,low⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have pos : 0 < u d := div_pos (best_bounds hs ht _ _).1 (Real.exp_pos _)
  refine ⟨c * u d,mul_pos hc pos,fun N => (best_realized hs ht N r).weaken ?_⟩
  let j : Fin M := ⟨N % M, Nat.mod_lt N hm⟩
  let L := M * (N / M)
  have len : L + j.val = N := Nat.div_add_mod N M
  have tail : u d * Real.exp (-(j.val:ℝ)*a) ≤ bestSuccess S T j.val r :=
    (le_div_iff₀ (Real.exp_pos _)).mp (low j (Finset.mem_univ j))
  have chain := best_join (r := r) (s := r) (q := r) hs ht L j.val
    (by rw [Nat.cast_add,add_mul])
  rw [len] at chain
  refine le_trans ?_ chain
  have eq : Real.exp (-(N:ℝ)*a) = Real.exp (-(L:ℝ)*a) * Real.exp (-(j.val:ℝ)*a) := by
    rw [← Real.exp_add,← len, Nat.cast_add, neg_add, add_mul]
  rw [eq, mul_mul_mul_comm]
  exact mul_le_mul ((h (N/M)).le_best hs) tail (mul_pos pos (Real.exp_pos _)).le
    (best_bounds hs ht L r).1.le

/-- Compactness gives a common exponential success bound at every length. -/
theorem strong_all_lengths (hs : StateFamily S) (ht : StateFamily T) (hc : IsCompact S)
    (h : ∀ Z ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ p : ℝ, Real.exp (-(n:ℝ)*a) < p ∧
      StrongFeasible {Z} T n r p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, StrongFeasible S T n r (c*Real.exp (-(n:ℝ)*a)) := by
  obtain ⟨M,hm,c,hc',cover⟩ := strong_cover hs ht hc h
  exact strong_fill_lengths hs ht hm hc' cover

end QuantumSpectral
