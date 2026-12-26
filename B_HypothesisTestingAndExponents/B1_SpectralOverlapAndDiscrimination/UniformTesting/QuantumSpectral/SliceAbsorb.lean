import QuantumSpectral.SliceGrid
import QuantumSpectral.SliceSeries
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

def capDegree (L n : ℕ) : ℕ := 3*L*(n+1)^2

private theorem grow_two (n : ℕ) : (n:ℝ)+1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem mesh_degree_growth (hc : 0 < c) (n L : ℕ) :
    (2:ℝ)^(L*(n+1)) ≤
      (meshLevel c n 1 / meshLevel c (2*n+1) 1) ^ capDegree L n := by
  let a := meshLevel c n 1 / meshLevel c (2*n+1) 1
  have e : a = 1 + 1/((2*n+3:ℕ):ℝ) := by
    unfold a meshLevel
    push_cast
    field_simp
    ring
  have ha : 1 ≤ a := by rw [e]; exact le_add_of_nonneg_right (by positivity)
  have step : 2 ≤ a^(2*n+3) := by
    rw [e]
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / ((2*n+3:ℕ):ℝ) by
      exact le_trans (by norm_num) (by positivity : (0:ℝ) ≤ _)) (2*n+3)
    rw [mul_one_div,div_self (by positivity)] at h
    exact le_trans (by norm_num) h
  refine (pow_le_pow_left₀ (by norm_num) step (L*(n+1))).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_right₀ ha
  unfold capDegree
  nlinarith [Nat.zero_le (L*n)]

theorem absorb_degree {D M : ℝ} (hD : 0 < D) (hc : 0 < c) (hm : c ≤ M) (s : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ,
      D*((n:ℝ)+1)^s ≤ (c/M)^n * (2:ℝ)^(L*(n+1)) := by
  have hp := hc.trans_le hm
  obtain ⟨L,hL⟩ := exists_nat_gt ((1+D)*(2:ℝ)^s*(M/c))
  have ll : 0 < L := by exact_mod_cast (show (0:ℝ)<L by exact lt_trans (by positivity) hL)
  have m1 : 1 ≤ M/c := (one_le_div hc).mpr hm
  have k : (1+D)*2^s*(M/c) ≤ 2^L :=
    hL.le.trans ((le_add_of_nonneg_right zero_le_one).trans (grow_two L))
  refine ⟨L,ll,fun n => ?_⟩
  have ld : D ≤ (1+D)^(n+1) := by
    exact (show D ≤ 1+D by linarith).trans
      (le_self_pow₀ (by linarith) (by omega))
  have hn : ((n:ℝ)+1)^s ≤ ((2:ℝ)^s)^(n+1) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((grow_two n).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) _
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (c^n),
      ← div_le_iff₀ (by positivity),mul_div_assoc,← div_pow,pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) k (n+1))
  rw [mul_pow,mul_pow]
  exact mul_le_mul (mul_le_mul ld hn (by positivity) (by positivity))
    (pow_le_pow_right₀ m1 (by omega)) (by positivity) (by positivity)

theorem mesh_tail_quadratic {M B : ℝ} (hc : 0 < c) (hm : c ≤ M)
    (hb : 0 < B) (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, let N := capDegree L n
      B*((N:ℝ)+1)^k*c^N / (meshLevel c n 1)^N ≤ (c/M)^n := by
  let D := B*(((k:ℝ)+1)*3)^(k+1)
  obtain ⟨L,hL,dom⟩ := absorb_degree (show 0 < D by unfold D; positivity) hc hm (k+1)
  refine ⟨L,hL,fun n => ?_⟩
  let N := capDegree L n
  let t := meshLevel c n 1
  let u := meshLevel c (2*n+1) 1
  have ut : c < u := (mesh_identities hc (2*n+1)).1
  have hu := hc.trans ut
  have ht : 0 < t := hc.trans (mesh_identities hc n).1
  have hp := hc.trans_le hm
  have big := sliceSeries_bound k hc ut hb N
  have lim : B*((N:ℝ)+1)^k*c^N/u^N ≤ D*((n:ℝ)+1)^(k+1) := by
    refine (Finset.single_le_sum (f:=fun j : ℕ => B*((j:ℝ)+1)^k*c^j/u^j)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans
      (big.trans ?_)
    have eq : ((k:ℝ)+1)/(1-c/u) = ((k:ℝ)+1)*(((2*n+1:ℕ):ℝ)+2) := by
      rw [← (mesh_identities hc (2*n+1)).2.2.1,mul_one_div]
    rw [eq]
    unfold D
    rw [mul_assoc,← mul_pow,mul_assoc]
    gcongr
    push_cast
    linarith
  have res := lim.trans ((dom n).trans
    (mul_le_mul_of_nonneg_left (mesh_degree_growth hc n L) (by positivity)))
  change B*((N:ℝ)+1)^k*c^N/t^N ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < (t/u)^N by positivity)
  rw [div_pow,div_mul_div_cancel₀ (show t^N ≠ 0 by positivity),← div_pow]
  exact res

end QuantumSpectral

#print axioms QuantumSpectral.capDegree
#print axioms QuantumSpectral.mesh_degree_growth
#print axioms QuantumSpectral.absorb_degree
#print axioms QuantumSpectral.mesh_tail_quadratic
