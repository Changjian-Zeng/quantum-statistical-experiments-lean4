import SymmetricReturn.Approximation
import SymmetricReturn.Dimension

noncomputable section
namespace SymmetricReturn
open Real LatticeReturn AuxiliaryRadius QuantumCommon FlagCriteria.Radius Filter Topology
open LatticeReturn.Family

theorem all_losses {C D : Step} {J : ℝ} (h : Contact C D J) (hj : 0 < J) :
    ∃ (m : ℕ) (A : ℝ) (P : Profile m), 0 < A ∧ (∀ i, 0 < P.p i) ∧ P.bound A ∧
      ∀ᶠ n : ℕ in atTop, information (P.aux n) ≤ A*√(n:ℝ)/2+1/2 ∧
        ∀ d : ℕ, 1 ≤ d → available C.diagonal D.diagonal d n (P.aux n) := by
  obtain ⟨m,A,P,ha,hp,hb,_,_,q,_⟩ := finite_return h hj 1 Nat.zero_lt_one
  refine ⟨m,A,P,ha,hp,hb,?_⟩
  filter_upwards [q] with n hn
  have stable := fixed_stable C.diagonal D.diagonal (P.aux n)
    (fun i => (C.diagonal_state i).2) (fun i => (D.diagonal_state i).2)
  exact ⟨hn.2,fun d hd => ⟨hn.1.1,stable.down hn.1.2 (by omega)⟩⟩

theorem classical_family (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target k ∧
      ∃ (m : ℕ) (A : ℝ) (P : Profile m), 0 < A ∧ (∀ i, 0 < P.p i) ∧ P.bound A ∧
        ∀ᶠ n : ℕ in atTop,
          (∀ t : ℕ, plainBlocks C.diagonal base.diagonal n t ↔ t ≤ n-k) ∧
          IsLeast {r : ℕ | ∃ K : Register r, available C.diagonal base.diagonal (k-1) n K} 2 ∧
          information (P.aux n) ≤ A*√(n:ℝ)/2+1/2 ∧
          ∀ d : ℕ, 1 ≤ d → available C.diagonal base.diagonal d n (P.aux n) := by
  obtain ⟨B,a,hb,ha,ha',h,hu,_⟩ := concrete_family k hk
  let C := spread B a hb ha ha'
  have level : log (sqrt (base.variance 0 / C.variance 0)) = cost*((k:ℝ)-1/2) := by
    rw [base_var,show C.variance 0 = target k from hu,target_eq]
  obtain ⟨m,A,P,hA,hp,hy,q⟩ := all_losses h cost_pos
  refine ⟨B,a,hb,ha,ha',h,hu,m,A,P,hA,hp,hy,?_⟩
  exact (ordinary_max h cost_pos k hk level).and
    ((least_dimension h cost_pos cost_small k hk level).and q)

end SymmetricReturn
