import QuantumSpectral.SliceJoin
import QuantumSpectral.SliceForward
import QuantumSpectral.HomogeneousScale

/-! The separator of order N only needs decompositions up to N. -/
noncomputable section
namespace QuantumSpectral
open Matrix Finset
variable {m : ℕ} {A B : Set (Space m)} {t C ε : ℝ} {N : ℕ}

theorem DegreeSplit.approx (h : DegreeSplit A B t C ε N) :
    ApproxSplit A B t C ε := by
  obtain ⟨f,hf,l,r,ll,rr,_⟩ := h
  exact ⟨f,hf,l,r,ll,rr⟩

theorem DegreeSplit.raise {L : ℕ} (h : DegreeSplit A B t C ε N) (le : N ≤ L) :
    DegreeSplit A B t C ε L := by
  obtain ⟨f,hf,l,r,ll,rr,deg⟩ := h
  refine ⟨f,hf,l,r,ll,rr,fun Z => ?_⟩
  obtain ⟨u,hu⟩ := deg Z
  refine ⟨fun j => if j ≤ N then u j else 0,fun z => ?_⟩
  rw [hu]
  refine Eq.trans (sum_congr (s₂ := range (N+1)) rfl
    (g := fun j => z^j * (if j ≤ N then u j else 0)) ?_) ?_
  · intro j hj
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
  · apply sum_subset (range_mono (Nat.succ_le_succ le))
    intro j _ hj
    rw [ite_eq_right (fun k => hj (mem_range.mpr (Nat.lt_succ_of_le k))),mul_zero]

theorem degreeSplit_of_prefix {M D : ℝ} {b : ℕ → ℝ}
    (ht : 0 < t) (hm : 0 ≤ M) (top : ∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M)
    (N : ℕ) (dec : ∀ n, n ≤ N → Decomposes A B n (b n))
    (bound : ∑ j ∈ Finset.range (N+1), b j / t^j ≤ D) :
    DegreeSplit A B t ((1+M/t)*D) (b N/t^N) N := by
  let a (j : ℕ) := if j ≤ N then b j else M^j
  have ext (j : ℕ) : Decomposes A B j (a j) := by
    by_cases hi : j ≤ N
    · simpa only [a,ite_eq_left hi] using dec j hi
    simp only [a,ite_eq_right hi]
    refine ⟨_,homogeneous_zero m j,fun _ _ => ?_,fun Z hz => ?_⟩
    · rw [norm_zero]
      exact pow_nonneg hm _
    · rw [sub_zero,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (top Z (.inr hz)) j
  have lim : ∑ j ∈ range (N+1), a j / t^j ≤ D := by
    refine le_trans (le_of_eq ?_) bound
    exact sum_congr rfl fun j hj => by simp only [a,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
  simpa only [a,ite_eq_left (le_refl N)] using degreeSplit_of_decomposes ht hm top ext N lim

end QuantumSpectral

#print axioms QuantumSpectral.DegreeSplit.approx
#print axioms QuantumSpectral.DegreeSplit.raise
#print axioms QuantumSpectral.degreeSplit_of_prefix
