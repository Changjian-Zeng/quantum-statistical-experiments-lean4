import NxSelectGroup
import NcManyRestrictInset

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r


scoped notation "SelectEncode" => (fun (Q : Type) (m l : ℕ) {U : Type}
    [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] (u : U) =>
  BMat (Function.comp (manyIn Q : Space m U (Register m l Q) → Space m (U ⊕ Q) (Register m l Q))
    (sparseEncode u : Sparse m l U Q → Space m U (Register m l Q))) *
    (BMat (Subtype.val : Sparse m l U Q → Fin m → U ⊕ Q))ᴴ)

omit [Fintype D] in
theorem select_main_eq (K g : ℕ) (f : Sx → Sq W) (S : Sx) (hs : S.card < K/3) :
    SelectMain K g (fun x => f x.2) S =
    1 + ∑ t : Sx with Disjoint S t ∧ 1 ≤ t.card ∧ t.card ≤ g, f t := by
  apply congrArg (1 + ·)
  refine sum_bij' (fun x _ => x.2) (fun t _ => (S,t)) ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨s,t⟩ hx
    simp only [mem_filter,count_mem,subset_univ,mem_univ,true_and] at hx ⊢
    exact ⟨hx.2 ▸ hx.1.1,hx.1.2.2⟩
  · intro t ht
    simp only [mem_filter,count_mem,subset_univ,mem_univ,true_and] at ht ⊢
    exact ⟨⟨ht.1,hs,ht.2⟩,trivial⟩
  intro x hx
  exact Prod.ext (mem_filter.mp hx).2.symm rfl

omit [Fintype D] in
theorem select_main_top (K g : ℕ) (A : Sx × Sx → Sq W) (S : Sx) (hs : K/3 ≤ S.card) :
    SelectMain K g A S = 1 := by
  have he : (countPairs univ (K/3) g).filter (fun x : Sx × Sx => x.1 = S) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hm,hx⟩ := mem_filter.mp hx
    exact hs.not_gt (hx ▸ (count_mem.mp hm).2.2.1)
  dsimp only
  rw [he,sum_empty,add_zero]

end NoncommutingTargetRates
