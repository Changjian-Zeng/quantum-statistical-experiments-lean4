import SymmetricReturn.ChannelTests
import SymmetricReturn.Window

noncomputable section
namespace SymmetricReturn
open LatticeReturn AuxiliaryRadius Real Filter Topology QuantumCommon FlagCriteria.Radius
open Matrix BlockDiagMemory
open scoped Kronecker
variable {m d : ℕ} {C D : Step} {J A : ℝ}

namespace Profile
variable (P : Profile m)

theorem pair (n : ℕ) : PairwiseAux (P.aux n) :=
  ⟨P.size,fun _ => row_state P.nonneg P.total _,
    fun _ _ => row_overlap_pos P.nonneg P.total _ _⟩

theorem fidelity (n : ℕ) :
    rootFidelity (P.aux n 0) (P.aux n 1) = 1/partition P.p (lattice P.y n) := by
  exact row_fidelity P.nonneg P.total (P.part n)

theorem reading_le (hb : ∀ i, 0 < P.p i → |P.y i| ≤ A) (n : ℕ) :
    information (P.aux n) ≤ A*√(n:ℝ)/2+1/2 :=
  fidelity_bound P.nonneg P.total (P.part n) (fun i hi => lattice_bound (hb i hi) n)

theorem reading_lt (hb : ∀ i, 0 < P.p i → |P.y i| ≤ A) (b : ℝ) (h : A/2 < b) :
    ∀ᶠ n : ℕ in atTop, information (P.aux n) < b * √(n:ℝ) := by
  have t : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_gt_atTop ((1/2)/(b-A/2)))] with n hn
  linarith only [P.reading_le hb n, (div_lt_iff₀ (sub_pos.mpr h)).mp hn]

theorem valid (hp : ∀ i, 0 < P.p i) (n : ℕ) : positiveRows (P.rows n) := by
  refine ⟨P.size,?_,fun _ => row_sum P.nonneg P.total _⟩
  intro i j
  exact div_pos (mul_pos (hp j) (exp_pos _)) (partition_pos P.nonneg P.total _)

theorem bounded : ∃ r : ℝ, P.bound r := by
  have h : Set.Finite (Set.range fun i => |P.y i|) := Set.finite_range _
  obtain ⟨r,hr⟩ := h.bddAbove
  exact ⟨r,fun i => hr (Set.mem_range_self i)⟩

theorem implement (h : Contact C D J)
    (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J)) :
    ∀ᶠ n : ℕ in atTop, available C.diagonal D.diagonal d n (P.aux n) := by
  obtain ⟨r,hr⟩ := P.bounded
  filter_upwards [tests_eventually P h hr cmp,eventually_ge_atTop d] with n ht hd
  exact ⟨P.pair n,channel_of_tests P h hr hd ht⟩

theorem simultaneous (h : Contact C D J)
    (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J))
    (hb : ∀ i, 0 < P.p i → |P.y i| ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      PairwiseAux (P.aux n) ∧ information (P.aux n) ≤ A*√(n:ℝ)/2+1/2 ∧
      ∃ Φ : CPTPMap ((Fin n → C.I) × Fin m) ((Fin (n-d) → D.I) × Fin m),
        ∀ i, Φ.apply (tensorPowerMat (C.diagonal i) n ⊗ₖ P.aux n i) =
          tensorPowerMat (D.diagonal i) (n-d) ⊗ₖ P.aux n i := by
  filter_upwards [P.implement h cmp] with n g
  exact ⟨g.1,P.reading_le hb n,g.2⟩

theorem common {U : Type} [Fintype U] [DecidableEq U]
    (h : Contact C D J) (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J))
    (T : Fin 2 → Matrix U U ℂ) (ht : ∀ i, IsQuantumState (T i)) :
    ∀ᶠ n : ℕ in atTop, available (fun i => C.diagonal i ⊗ₖ T i)
      (fun i => D.diagonal i ⊗ₖ T i) d n (P.aux n) := by
  filter_upwards [P.implement h cmp] with n g
  exact ⟨g.1,fixed_tensor T (fun i => (ht i).2) (Nat.sub_le _ _) g.2⟩

theorem upper (h : Contact C D J) (hp : ∀ i, 0 < P.p i)
    (hb : P.bound A) (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J)) :
    classicalUpper C.diagonal D.diagonal d A := by
  intro b b₀
  refine ⟨m,?_⟩
  filter_upwards [P.implement h cmp,P.reading_lt (fun i _ => hb i) b b₀] with n g ht
  exact ⟨m,le_rfl,P.rows n,P.valid hp n,g.2,(classical_information (P.valid hp n)).symm.trans_lt ht⟩
end Profile
end SymmetricReturn
