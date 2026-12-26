import ArcResult

noncomputable section
namespace ArcOrder
open QuantumCommon Set

variable {F : ℕ → ℕ → Prop} {P : ℝ → Prop}

theorem eventual_block_closure : eventualRates F ⊆ closure (blockSlopes F) := by
  rintro r ⟨hr,N,h⟩
  apply Metric.mem_closure_iff.mpr
  intro ε e
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (1 / ε))
  obtain ⟨a,b⟩ := max_lt_iff.mp hn
  have p : (0 : ℝ) < n := lt_trans (by positivity) b
  have v : 0 < n := by exact_mod_cast p
  refine ⟨(⌊r * n⌋₊ : ℝ)/n, ⟨n,_,v,h n (by exact_mod_cast a.le),rfl⟩, ?_⟩
  have l := (div_le_iff₀ p).mpr (Nat.floor_le (mul_nonneg hr p.le))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr l), sub_lt_comm]
  apply (lt_div_iff₀ p).mpr
  have b' := (div_lt_iff₀ e).mp b
  nlinarith [Nat.lt_floor_add_one (r * n)]

theorem closed_eventual (hs : BlockStable F) (nc : IsClosed {r | P r})
    (safe : ∀ x ∈ blockSlopes F, P x)
    (lower : ∀ R, P R → ∀ r, 0 ≤ r → r < R → EventuallyFloor F r) :
    closure (eventualRates F) = {r | 0 ≤ r ∧ P r} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_Ici.inter nc)
    intro r e
    exact ⟨e.1, closure_minimal (t := {r | P r}) (fun x h => safe x h) nc
      (eventual_block_closure e)⟩
  rintro R ⟨hr,h⟩
  rcases hr.eq_or_lt with z | p
  · rw [← z]
    exact subset_closure (show (0 : ℝ) ∈ eventualRates F from
      ⟨le_rfl, 0, fun n _ => by simpa using hs.empty n⟩)
  have s : Ico 0 R ⊆ eventualRates F := fun r a => ⟨a.1, lower R h r a.1 a.2⟩
  apply closure_mono s
  rw [closure_Ico p.ne]
  exact ⟨hr,le_rfl⟩

theorem closed_blocks (hs : BlockStable F) (nc : IsClosed {r | P r})
    (safe : ∀ x ∈ blockSlopes F, P x)
    (lower : ∀ R, P R → ∀ r, 0 ≤ r → r < R → EventuallyFloor F r) :
    closure (blockSlopes F) = {r | 0 ≤ r ∧ P r} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_Ici.inter nc)
    intro r e
    refine ⟨?_, safe r e⟩
    obtain ⟨n,m,_,_,rfl⟩ := e
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [← closed_eventual hs nc safe lower]
  exact closure_minimal eventual_block_closure isClosed_closure

end ArcOrder
#print axioms ArcOrder.eventual_block_closure
#print axioms ArcOrder.closed_eventual
#print axioms ArcOrder.closed_blocks
