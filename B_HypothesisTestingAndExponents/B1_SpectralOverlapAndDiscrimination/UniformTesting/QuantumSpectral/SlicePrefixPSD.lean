import QuantumSpectral.SlicePrefix
import QuantumSpectral.SliceDegreeBound
import QuantumSpectral.SlicePSD

/-! A finite initial segment of actual losses suffices for a degree-controlled
separator at one scale. No estimate on the remaining losses is used. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S R : Set (Space m)} {c C M : ℝ}

theorem quadratic_of_prefix (hc : 0 < c) (hm : c ≤ M)
    (top : ∀ Z ∈ S ∪ R, ‖Z.trace‖ ≤ M) {B : ℝ} (hb : 0 < B) (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ,
      (∀ n : ℕ, n ≤ capDegree L N → Decomposes S R n (B*((n:ℝ)+1)^k*c^n)) →
      DegreeSplit S R (meshLevel c N 1)
        (((1+M/c)*B*((k:ℝ)+1)^(k+1)*2^(k+1))*((N:ℝ)+1)^(k+1))
        ((c/M)^N) (capDegree L N) := by
  obtain ⟨L,hL,hN⟩ := mesh_tail_quadratic hc hm hb k
  have hp := hc.trans_le hm
  refine ⟨L,hL,fun N dec => ?_⟩
  obtain ⟨e,_,eq,_⟩ := mesh_identities hc N
  have ht := hc.trans e
  have a := degreeSplit_of_prefix ht hp.le top (capDegree L N) dec
    (sliceSeries_bound k hc e hb _)
  apply a.relax _ (hN N)
  rw [show ((k:ℝ)+1)/(1-c/meshLevel c N 1) = ((k:ℝ)+1)*((N:ℝ)+2) by
    rw [← eq,mul_one_div]]
  have le := div_le_div_of_nonneg_left hp.le hc e.le
  calc
    _ ≤ (1+M/c)*(B*(((k:ℝ)+1)*(2*((N:ℝ)+1)))^(k+1)) := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow,mul_pow]; ring

variable (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
    (hc : 0 < c) (hC : 0 < C) (k : ℕ)
include ks kr ns nr hs hr hc hC

theorem quadratic_of_loss_prefix_at_psd (hm : c ≤ M)
    (top : ∀ Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R), ‖Z.trace‖ ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ,
      (∀ n : ℕ, 0 < n → n ≤ capDegree L N →
        blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) →
      DegreeSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        (meshLevel c N 1) (K*((N:ℝ)+1)^((k+1)/2+1)) ((c/M)^N) (capDegree L N) := by
  obtain ⟨L,hL,g⟩ := quadratic_of_prefix hc hm top
    (by positivity : 0 < max 1 (Real.sqrt C)) ((k+1)/2)
  have mp := hc.trans_le hm
  refine ⟨(1+M/c)*max 1 (Real.sqrt C)*((((k+1)/2:ℕ):ℝ)+1)^((k+1)/2+1)*2^((k+1)/2+1),
    by positivity,L,hL,fun N loss => g N ?_⟩
  intro n hi
  by_cases hn : n = 0
  · subst n
    refine ⟨_,homogeneous_zero m 0,?_,?_⟩
    · intro Z _
      simp
    · intro Z _
      simp
  apply slice_back_at_psd ks kr ns nr hs hr d r (by positivity)
  apply (loss n (Nat.pos_of_ne_zero hn) hi).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
  have hh : C ≤ (max 1 (Real.sqrt C))^2 :=
    (Real.sq_sqrt hC.le).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg C) (le_max_right 1 _) 2)
  have hl : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_right₀ hl (by omega)) (by positivity) (sq_nonneg _))
    (by positivity)

theorem quadratic_of_loss_prefix_psd :
    ∃ M : ℝ, c ≤ M ∧
      (∀ Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R), ‖Z.trace‖ ≤ M) ∧
    ∃ K : ℝ, 0 < K ∧ ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ,
      (∀ n : ℕ, 0 < n → n ≤ capDegree L N →
        blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) →
      DegreeSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        (meshLevel c N 1) (K*((N:ℝ)+1)^((k+1)/2+1)) ((c/M)^N) (capDegree L N) := by
  obtain ⟨T,_,top⟩ := slice_trace_bound (root_compact_psd d ks hs) (root_compact_psd r kr hr)
  have bound (Z) (hz : Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R)) :=
    (top Z hz).trans (le_max_right c T)
  exact ⟨max c T,le_max_left c T,bound,
    quadratic_of_loss_prefix_at_psd ks kr ns nr hs hr d r hc hC k (le_max_left c T) bound⟩

theorem failure_witness_psd (hm : c ≤ M)
    (top : ∀ Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R), ‖Z.trace‖ ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ,
      ¬ DegreeSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        (meshLevel c N 1) (K*((N:ℝ)+1)^((k+1)/2+1)) ((c/M)^N) (capDegree L N) →
      ∃ n : ℕ, 0 < n ∧ n ≤ capDegree L N ∧
        C*((n:ℝ)+1)^k*c^(2*n) < blockLoss S R d r n := by
  obtain ⟨K,hK,L,hL,g⟩ := quadratic_of_loss_prefix_at_psd ks kr ns nr hs hr d r hc hC k hm top
  refine ⟨K,hK,L,hL,fun N fail => ?_⟩
  by_contra! h
  exact fail (g N h)

end QuantumSpectral

#print axioms QuantumSpectral.quadratic_of_prefix
#print axioms QuantumSpectral.quadratic_of_loss_prefix_at_psd
#print axioms QuantumSpectral.quadratic_of_loss_prefix_psd
#print axioms QuantumSpectral.failure_witness_psd
