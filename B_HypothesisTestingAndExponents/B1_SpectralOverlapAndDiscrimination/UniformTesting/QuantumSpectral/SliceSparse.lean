import QuantumSpectral.SliceGrid

/-! A certificate at a dyadic scale works for every block in its lower half. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S R : Set (Space m)}

def SparseSplit (A B : Set (Space m)) (c M K : ℝ) (s : ℕ) : Prop :=
  ∀ j : ℕ, ApproxSplit A B (meshLevel c (2^j) 1)
    (K*(((2^j : ℕ):ℝ)+1)^s) ((c/M)^(2^j : ℕ))

private theorem dyadic_cover (n : ℕ) (hn : 0 < n) :
    ∃ j : ℕ, n ≤ 2^j ∧ 2^j < 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases ht : 0 < n
    · obtain ⟨j,hj,hu⟩ := ih ht
      by_cases he : n+1 ≤ 2^j
      · exact ⟨j,he,by omega⟩
      · exact ⟨j+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩
    · exact ⟨0,by simp; omega,by simp; omega⟩

/-- A certificate at scale N gives the decomposition at any positive n in (N/2,N].
Use the slice level of N but the larger radial cutoff of n. -/
theorem sparse_interval {c M K : ℝ} {s N n : ℕ}
    (hc : 0 < c) (hm : c ≤ M) (hk : 0 < K)
    (top : ∀ Z ∈ leftDomain S ∪ rightDomain R, ‖Z.trace‖ ≤ M)
    (cert : ApproxSplit (leftDomain S) (rightDomain R)
      (meshLevel c N 1) (K*((N:ℝ)+1)^s) ((c/M)^N))
    (lo : n ≤ N) (hi : N < 2*n) :
    Decomposes (leftDomain S) (rightDomain R) n
      (((1+3*(K*2^s))*Real.exp 2)*((n:ℝ)+1)^(s+1)*c^n) := by
  have mp := hc.trans_le hm
  obtain ⟨a,b,_,_⟩ := mesh_identities hc n
  have tN := hc.trans (mesh_identities hc N).1
  have ant : meshLevel c N 1 ≤ meshLevel c n 1 := by
    unfold meshLevel
    gcongr
  have qp := hc.trans (a.trans b)
  have small : (c/M)^N ≤ (meshLevel c n 2)^n/M^n := by
    rw [← div_pow]
    exact (pow_le_pow_of_le_one (div_nonneg hc.le mp.le)
      ((div_le_one mp).mpr hm) lo).trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (a.trans b).le mp.le) n)
  obtain ⟨f,hf,l,r,ll,rr⟩ := cert
  have cut : ApproxSplit (leftDomain S) (rightDomain R)
      (meshLevel c N 1) (K*((N:ℝ)+1)^s) ((meshLevel c n 2)^n/M^n) :=
    ⟨f,hf,l,r,fun Z hz e => (ll Z hz e).trans small,fun Z hz e => (rr Z hz e).trans small⟩
  obtain ⟨g,hg,L,U⟩ := split_at_degree tN (ant.trans_lt b) (by positivity : 0 ≤ K*((N:ℝ)+1)^s)
    mp top n cut
  have resize : K*((N:ℝ)+1)^s ≤ K*2^s*((n:ℝ)+1)^s := by
    rw [mul_assoc,← mul_pow]
    have hh : (N:ℝ) < 2*n := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) s) hk.le
  have rad : 1-meshLevel c n 1/meshLevel c n 2 ≤ 1-meshLevel c N 1/meshLevel c n 2 :=
    sub_le_sub_left (div_le_div_of_nonneg_right ant qp.le) _
  have den := sub_pos.mpr ((div_lt_one qp).mpr b)
  have step := div_le_div_of_nonneg_left (by positivity : 0 ≤ K*((N:ℝ)+1)^s) den rad
  have final := (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) step)
    (pow_nonneg qp.le n)).trans (mesh_product hc (by positivity) n s resize)
  exact ⟨g,hg,fun Z hz => (L Z hz).trans final, fun Z hz => (U Z hz).trans final⟩

theorem sparse_decompose {c M K : ℝ} {s : ℕ} (hc : 0 < c) (hm : c ≤ M) (hk : 0 < K)
    (top : ∀ Z ∈ leftDomain S ∪ rightDomain R, ‖Z.trace‖ ≤ M)
    (cert : SparseSplit (leftDomain S) (rightDomain R) c M K s)
    (n : ℕ) (hn : 0 < n) :
    Decomposes (leftDomain S) (rightDomain R) n
      (((1+3*(K*2^s))*Real.exp 2)*((n:ℝ)+1)^(s+1)*c^n) := by
  obtain ⟨j,lo,hi⟩ := dyadic_cover n hn
  exact sparse_interval hc hm hk top (cert j) lo hi

theorem sparse_loss (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
    {c M K : ℝ} {s : ℕ} (hc : 0 < c) (hm : c ≤ M) (hk : 0 < K)
    (top : ∀ Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R), ‖Z.trace‖ ≤ M)
    (cert : SparseSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c M K s) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n) := by
  refine ⟨4*((1+3*(K*2^s))*Real.exp 2)^2,by positivity,2*m^2+(s+1)*2,fun n hn => ?_⟩
  refine (polynomial_upper ns nr hs hr (sparse_decompose hc hm hk top cert n hn)).trans_eq ?_
  rw [overhead,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2,pow_add]
  ring

end QuantumSpectral

#print axioms QuantumSpectral.SparseSplit
#print axioms QuantumSpectral.sparse_interval
#print axioms QuantumSpectral.sparse_decompose
#print axioms QuantumSpectral.sparse_loss
