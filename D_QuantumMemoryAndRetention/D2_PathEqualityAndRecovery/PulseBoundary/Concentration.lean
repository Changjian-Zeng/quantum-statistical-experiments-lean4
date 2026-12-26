import Delivery

noncomputable section
namespace LieMemory
open Matrix Module QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {h d n m k e t : ℕ} {X : Fin h → Space d}
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

theorem compressed_trace {r : ℕ} {N : Matrix ο ο ℂ} {L : ℝ}
    (cap : N ≤ L • (1 : Matrix ο ο ℂ)) {U : Matrix ο (Fin r) ℂ} (hu : Uᴴ * U = 1) :
    (Uᴴ * N * U).trace.re ≤ L * r := by
  have a := Complex.nonneg_iff.mp
    (((Matrix.le_iff.mp cap).conjTranspose_mul_mul_same U).trace_nonneg)
  have b := a.1
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    hu,trace_sub,trace_smul,trace_one,Fintype.card_fin] at b
  simpa only [Complex.sub_re, Complex.smul_re, Complex.natCast_re, smul_eq_mul,sub_nonneg] using b

structure Projected (Φ : CPTPMap ι ο) (n m e : ℕ) (R : ℝ) where
  weight : Fin Φ.krausLen → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  frame : (j : Fin Φ.krausLen) → Matrix ο (Fin (Φ.kraus j).rank) ℂ
  iso : ∀ j, (frame j)ᴴ * frame j = 1
  covers : ∀ j, frame j * (frame j)ᴴ * Φ.kraus j = Φ.kraus j
  effect : Matrix ο ο ℂ
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  domination : effect ≤ mass • (1 : Matrix ο ο ℂ)
  local_bound : mass * (m:ℝ)^e ≤ R * (((n-m:ℕ):ℝ)+1)^(3*e)
  success : 1/4 ≤ ∑ j, weight j * ((frame j)ᴴ * effect * frame j).trace.re

variable {R : ℝ}

theorem Projected.lower {Φ : CPTPMap ι ο} (E : Projected Φ n m e R)
    (rank : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  have a : (1:ℝ)/4 ≤ E.mass * k := by
    refine E.success.trans ?_
    calc
      _ ≤ ∑ j, E.weight j * (E.mass * k) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          ((compressed_trace E.domination (E.iso j)).trans ?_) (E.nonneg j)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank j) E.mass_nonneg
      _ = _ := by rw [← Finset.sum_mul,E.total,one_mul]
  have b := mul_le_mul_of_nonneg_right a (pow_nonneg (Nat.cast_nonneg m) e)
  have c := mul_le_mul_of_nonneg_right E.local_bound (Nat.cast_nonneg (α := ℝ) k)
  linarith

def TestInput (aux : Bool) (X : Fin h → Space d) (n m e : ℕ) (R : ℝ) :=
  (∀ Φ : CPTPMap (Word d n) (Word d m), (∀ i, Φ.apply (copies X n i) = copies X m i) →
    Nonempty (Projected Φ n m e R)) ∧
  (aux = true → ∀ a, ∀ A : Fin h → Space a, Admissible A →
    ∀ Φ : CPTPMap (Word d n × Fin a) (Word d m × Fin a),
    (∀ i, Φ.apply (copies X n i ⊗ₖ A i) = copies X m i ⊗ₖ A i) →
    Nonempty (Projected Φ n m e R))

theorem test_lower {aux : Bool} (T : TestInput aux X n m e R)
    (h : Feasible aux X n m k) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  rcases h.2 with ⟨Φ,hr,hΦ⟩ | ⟨ha,a,A,hA,Φ,hr,hΦ⟩
  · exact (T.1 Φ hΦ).some.lower hr
  · exact (T.2 ha a A hA Φ hΦ).some.lower hr

theorem uniform_bounds (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (ht : 0 < t) (hr : 0 < R)
    (B : ∀ m, OrderedBlocks X m (exponent X a) t)
    (T : ∀ n m, 0 < m → m ≤ n → TestInput aux X n m (exponent X a) R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, m ≤ n →
      c * max 1 ((m:ℝ) / (((n-m:ℕ):ℝ)+1)^3)^(exponent X a) ≤ (cost aux X n m : ℝ) ∧
      (cost aux X n m : ℝ) ≤ C * ((m:ℝ)+1)^(exponent X a) := by
  let e := exponent X a
  let c := min 1 (4*R)⁻¹
  refine ⟨c, (t:ℝ)^e, by unfold c; positivity, by positivity, fun n m le => ⟨?_, ?_⟩⟩
  · have hf := optimal aux hx le
    have k : 1 ≤ (cost aux X n m : ℝ) := by exact_mod_cast hf.1
    have c1 : c ≤ 1 := min_le_left _ _
    by_cases hm : m = 0
    · subst m
      simp only [Nat.cast_zero,zero_div,max_eq_left zero_le_one,one_pow,mul_one]
      exact c1.trans k
    let b : ℝ := ((n-m:ℕ):ℝ)+1
    by_cases hsmall : (m:ℝ) / b^3 ≤ 1
    · rw [max_eq_left hsmall,one_pow,mul_one]
      exact c1.trans k
    rw [max_eq_right (le_of_not_ge hsmall)]
    have h := test_lower (T n m (Nat.pos_of_ne_zero hm) le) hf
    have bp : 0 < b := by unfold b; positivity
    change c * ((m:ℝ) / b^3)^e ≤ _
    refine (mul_le_mul_of_nonneg_right (min_le_right 1 (4*R)⁻¹) (by positivity)).trans ?_
    rw [div_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact h.trans_eq (by change 4 * R * b^(3*e) * _ = _; ring)
  · exact_mod_cast ordered_upper aux hx le ht (B m)

end LieMemory
