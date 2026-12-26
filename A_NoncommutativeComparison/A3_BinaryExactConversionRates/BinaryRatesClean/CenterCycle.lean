import CycleBound
import CycleState

noncomputable section
namespace SingleSign
open QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {α : Type} [DecidableEq α]

def pathSwap (l : List α) : Equiv.Perm (Option α) :=
  (l.map (fun i => Equiv.swap none (some i))).prod

theorem pathSwap_append (l k : List α) :
    pathSwap (l ++ k) = pathSwap l * pathSwap k := by
  simp only [pathSwap, List.map_append, List.prod_append]

theorem pathSwap_reverse (l : List α) : pathSwap l.reverse = (pathSwap l)⁻¹ := by
  induction l with
  | nil => simp [pathSwap]
  | cons i l ih =>
    rw [List.reverse_cons, pathSwap_append, ih]
    simp only [pathSwap, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mul_inv_rev, Equiv.swap_inv]

theorem pathSwap_pair (l k : List α) :
    (pathSwap l)⁻¹ * pathSwap k = pathSwap (l.reverse ++ k) := by
  rw [pathSwap_append, pathSwap_reverse]

variable {N d : ℕ}

def centerList (r : Fin N) (i : Fin d) : List (Fin N × Fin d) :=
  List.ofFn (fun k : Fin i.val => (r, ⟨k.val, k.isLt.trans i.isLt⟩))

theorem centerList_nodup (r : Fin N) (i : Fin d) : (centerList r i).Nodup := by
  rw [centerList, List.nodup_ofFn]
  intro u v h
  exact Fin.ext (congrArg (fun p : Fin N × Fin d => p.2.val) h)

theorem centerList_pair {r t : Fin N} (ne : r ≠ t) (i j : Fin d) :
    (pathSwap (centerList r i))⁻¹ * pathSwap (centerList t j) =
      pathSwap ((centerList r i).reverse ++ centerList t j) ∧
    ((centerList r i).reverse ++ centerList t j).Nodup ∧
    ((centerList r i).reverse ++ centerList t j).length = i.val + j.val := by
  refine ⟨pathSwap_pair _ _, ?_, by simp [centerList]⟩
  apply (List.nodup_reverse.mpr (centerList_nodup r i)).append (centerList_nodup t j)
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp hy
  exact ne (congrArg Prod.fst (hu.trans hv.symm))

theorem cycle_copies_of_state {c : ℕ → ℂ}
    (h : ∀ d N : ℕ, ∃ τ : Equiv.Perm (Option (Fin N × Fin d)) → ℂ, CycleState τ ∧
      ∀ l : List (Fin N × Fin d), l.Nodup → τ (pathSwap l) = c (l.length + 1)) :
    CycleCopies c := by
  intro d N
  obtain ⟨τ,s,hτ⟩ := h d N
  let g := fun p : Fin N × Fin d => pathSwap (centerList p.1 p.2)
  refine ⟨_, s.positive _ g, ?_, ?_⟩
  · intro r t ne i j
    change τ ((pathSwap (centerList r i))⁻¹ * pathSwap (centerList t j)) =
      c (i.val + j.val + 1)
    obtain ⟨e,nd,len⟩ := centerList_pair ne i j
    rw [e, hτ _ nd, len]
  · intro r i j
    exact s.bound ((g (r,i))⁻¹ * g (r,j))

theorem cycle_positive_of_state {c : ℕ → ℂ}
    (h : ∀ d N : ℕ, ∃ τ : Equiv.Perm (Option (Fin N × Fin d)) → ℂ, CycleState τ ∧
      ∀ l : List (Fin N × Fin d), l.Nodup → τ (pathSwap l) = c (l.length + 1)) (d : ℕ) :
    (Matrix.of (fun i j : Fin d => c (i.val + j.val + 1))).PosSemidef :=
  cycle_positive (cycle_copies_of_state h) d

end SingleSign

#print axioms SingleSign.pathSwap
#print axioms SingleSign.pathSwap_append
#print axioms SingleSign.pathSwap_reverse
#print axioms SingleSign.pathSwap_pair
#print axioms SingleSign.centerList
#print axioms SingleSign.centerList_nodup
#print axioms SingleSign.centerList_pair
#print axioms SingleSign.cycle_copies_of_state
#print axioms SingleSign.cycle_positive_of_state
