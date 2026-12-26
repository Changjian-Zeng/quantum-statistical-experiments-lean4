import OrbitMinimum
import OrbitRays
import OrbitEndpoint

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

def fourRows := gapFlags publicPair

theorem fourRows_spec :
    (∀ i, IsQuantumState (fourRows i)) ∧
    (∀ i j, i ≠ j → ¬ LinearMap.range (fourRows i).mulVecLin ≤
      LinearMap.range (fourRows j).mulVecLin) ∧
    shortPair fourRows (gapHalf publicPair) ∧
    gapHalf publicPair 0 * gapHalf publicPair 1 ≠ gapHalf publicPair 1 * gapHalf publicPair 0 :=
  ⟨gap_flags_state (fun i => (publicPair_spec.1 i).1) (fun i => (publicPair_spec.1 i).2),
    fun _ _ h => gap_flags_separate publicPair h,
    gap_flags_short (fun i => (publicPair_spec.1 i).1),gap_half_noncommuting publicPair_spec.2⟩

/-- The same constant works for every finite nonorthogonal returned register
and a common channel with each Kraus matrix of rank at most k. -/
theorem one_less :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      RankExact n (LieMemory.copies fourRows n) (LieMemory.copies fourRows (n-1)) ∧
      (∀ k, RankExact k (LieMemory.copies fourRows n) (LieMemory.copies fourRows (n-1)) →
        c * n ≤ k) ∧
      ∀ (a k : ℕ) (D : Fin 2 → Space a), (∀ i, IsQuantumState (D i)) → D 0 * D 1 ≠ 0 →
        RankExact k (fun i => LieMemory.copies fourRows n i ⊗ₖ D i)
          (fun i => LieMemory.copies fourRows (n-1) i ⊗ₖ D i) → c * n ≤ k := by
  obtain ⟨hx,_,hp,hne⟩ := fourRows_spec
  obtain ⟨c,hc,lo⟩ := fixed_loss hx hp hne 1
  refine ⟨c,hc,?_⟩
  intro n hn
  have hl : n-(n-1) ≤ 1 := by omega
  refine ⟨?_,fun k h => (lo n (n-1) k hl (.inl h)).2,?_⟩
  · simpa only [fourRows,Nat.sub_add_cancel hn] using
      flags_upper publicPair publicPair_spec.1 (Nat.sub_le n 1)
  intro a k D hd hn' channel
  exact (lo n (n-1) k hl (.inr ⟨a,D,hd,hn',channel⟩)).2

/-- Both minima are attained, including when a new quantum register may
be chosen independently at every length. -/
theorem one_less_minimum :
    ∃ c : ℝ, 0 < c ∧ ∀ (aux : Bool) (n : ℕ), 0 < n →
      Feasible aux fourRows n (n-1) (cost aux fourRows n (n-1)) ∧
      c * n ≤ cost aux fourRows n (n-1) ∧ cost aux fourRows n (n-1) ≤ n := by
  obtain ⟨c,hc,h⟩ := flags_minimum publicPair_spec.1 publicPair_spec.2 1
  refine ⟨c,hc,?_⟩
  intro aux n hn
  simpa only [fourRows,Nat.sub_add_cancel hn] using h aux n (n-1) (Nat.sub_le n 1) (by omega)

/-- Explicit physical formulation with arbitrary finite classical outcomes.
The lower bound counts the returned system as part of the transmitted memory. -/
theorem one_less_memory :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      ViaMemory n (LieMemory.copies fourRows n) (LieMemory.copies fourRows (n-1)) ∧
      (∀ k, ViaMemory k (LieMemory.copies fourRows n) (LieMemory.copies fourRows (n-1)) →
        c * n ≤ k) ∧
      ∀ (a k : ℕ) (D : Fin 2 → Space a), (∀ i, IsQuantumState (D i)) → D 0 * D 1 ≠ 0 →
        ViaMemory k (fun i => LieMemory.copies fourRows n i ⊗ₖ D i)
          (fun i => LieMemory.copies fourRows (n-1) i ⊗ₖ D i) → c * n ≤ k := by
  obtain ⟨c,hc,all⟩ := one_less
  refine ⟨c,hc,?_⟩
  intro n hn
  obtain ⟨upper,bare,assisted⟩ := all n hn
  refine ⟨(memory_rank_iff _ _ _).mpr upper,fun k h => bare k ((memory_rank_iff _ _ _).mp h),?_⟩
  intro a k D hd hne h
  have : NeZero a := by
    constructor
    intro hz
    subst a
    apply hne
    ext i
    exact Fin.elim0 i
  exact assisted a k D hd hne ((memory_rank_iff _ _ _).mp h)

/-- With zero loss the exact minimum is n+1 for either choice of auxiliary policy. -/
theorem equal_length (aux : Bool) (n : ℕ) : cost aux fourRows n n = n+1 := by
  have upper : Feasible aux fourRows n n (n+1) :=
    ⟨Nat.succ_pos _,.inl (flags_upper publicPair publicPair_spec.1 le_rfl)⟩
  have best : Feasible aux fourRows n n (cost aux fourRows n n) :=
    Nat.sInf_mem (s := {k | Feasible aux fourRows n n k}) ⟨_,upper⟩
  refine Nat.le_antisymm (cost_le upper) ?_
  rcases best.2 with bare|⟨_,a,D,hd,ret⟩
  · exact flag_self_rank (n := n) publicPair_spec.1 publicPair_spec.2
      (D := fun _ => (1 : Space 1)) (fun _ => PosSemidef.one) (by simp) (trivial_rank bare)
  exact flag_self_rank (n := n) publicPair_spec.1 publicPair_spec.2
    (fun i => (hd.1 i).1) (admissible_pair.mp hd).2 ret

end OrbitFlags

#print axioms OrbitFlags.fourRows
#print axioms OrbitFlags.fourRows_spec
#print axioms OrbitFlags.one_less
#print axioms OrbitFlags.one_less_minimum
#print axioms OrbitFlags.one_less_memory
#print axioms OrbitFlags.equal_length
