import QuantumCommon.IndexEntireFrameSupport
import QuantumCommon.Transport

/-! A common support of rank two gives a faithful two-dimensional realization of all rows. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] {X : τ → Sq ι}

theorem indexDegree_rank_two (i : τ) (hx : ∀ j, IsQuantumState (X j))
    (hs : ∀ j k, supportedIn (X j) (X k)) (hr : (X i).rank = 2) :
    ∃ Z : τ → Sq (Fin 2), (∀ j, State (Z j)) ∧ Exact X Z ∧ Exact Z X ∧
      (∀ j k, X j ≠ X k ↔ Z j ≠ Z k) := by
  obtain ⟨H,f,d,_,V,hv,rv,_,xv,vx,_,_⟩ := index_support_frame i hx hs
  let e : Fin 2 ≃ H := (Fintype.equivFinOfCardEq ((rv i).trans hr)).symm
  let Z := fun j => (V j).submatrix e e
  have hZ (j : τ) : State (Z j) := by
    exact ⟨(hv j).1.submatrix e.injective, (e.sum_comp (fun k => V j k k)).trans (hv j).2⟩
  have xz : Exact X Z := (common_relabel_iff (Equiv.refl ι) e X V).mp xv
  have zx : Exact Z X := (common_relabel_iff e (Equiv.refl ι) V X).mp vx
  refine ⟨Z,hZ,xz,zx,?_⟩
  obtain ⟨T,hT⟩ := xz
  obtain ⟨U,hU⟩ := zx
  intro j k
  constructor
  · intro h g
    exact h ((hU j).symm.trans ((congrArg U.apply g).trans (hU k)))
  · intro h g
    exact h ((hT j).symm.trans ((congrArg T.apply g).trans (hT k)))

/-- Two distinct states cannot both live on a common line. -/
theorem indexDegree_rank_gt_one (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (hne : X i ≠ X j) :
    1 < (X i).rank := by
  obtain ⟨H,f,d,_,V,hv,rv,_,_,_,ne,_⟩ := index_support_frame i hx hs
  rw [← rv i]
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  by_contra h
  have : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
  have he (k : τ) (a b : H) : V k a b = 1 := by
    rw [Subsingleton.elim b a]
    have ht := (hv k).2
    rw [Matrix.trace, Finset.sum_eq_single a] at ht
    · exact ht
    · intro t _ hta
      exact (hta (Subsingleton.elim t a)).elim
    · simp
  apply (ne i j).mp hne
  ext a b : 1
  rw [he, he]

theorem indexDegree_rank_eq_two (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (hne : X i ≠ X j) (hr : (X i).rank ≤ 2) :
    (X i).rank = 2 :=
  le_antisymm hr (indexDegree_rank_gt_one i j hx hs hne)

end QuantumCommon
