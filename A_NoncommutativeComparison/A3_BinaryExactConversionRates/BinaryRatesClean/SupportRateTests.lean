import SupportRateFree
import QuantumCommon.Sufficient

noncomputable section
namespace ArcRates
open SlopeForms QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem product_crosses (hz : ∀ i, IsQuantumState (Z i)) :
    Z 0 * Z 1 ≠ 0 ↔ Crosses Z {0} {1} := by
  have e (x y : I → ℂ) :
      star (Z 0 *ᵥ x) ⬝ᵥ (Z 1 *ᵥ y) = star x ⬝ᵥ ((Z 0 * Z 1) *ᵥ y) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, (hz 0).1.1.eq, Matrix.mulVec_mulVec]
  constructor
  · intro h
    by_contra f
    apply h
    apply Matrix.ext_of_mulVec_single
    intro k
    let y : I → ℂ := Pi.single k 1
    let x := (Z 0 * Z 1) *ᵥ y
    rw [Matrix.zero_mulVec]
    change x = 0
    apply dotProduct_star_self_eq_zero.mp
    by_contra hn
    refine f ⟨Z 0 *ᵥ x, Z 1 *ᵥ y, ?_, ?_, ?_⟩
    · intro i hi
      rw [Set.mem_singleton_iff.mp hi]
      exact ⟨x, rfl⟩
    · intro i hi
      rw [Set.mem_singleton_iff.mp hi]
      exact ⟨y, rfl⟩
    · rw [e]
      exact hn
  · rintro ⟨v, w, hv, hw, ne⟩ h
    obtain ⟨x, hx⟩ := hv 0 (Set.mem_singleton _)
    obtain ⟨y, hy⟩ := hw 1 (Set.mem_singleton _)
    change Z 0 *ᵥ x = v at hx
    change Z 1 *ᵥ y = w at hy
    apply ne
    rw [← hx, ← hy, e, h, Matrix.zero_mulVec, dotProduct_zero]

theorem cross_small (hz : ∀ i, IsQuantumState (Z i)) (hp : Z 0 * Z 1 ≠ 0)
    (i j : Fin 2) : Crosses Z {i} {j} := by
  obtain ⟨x, y, hx, hy, h⟩ := (product_crosses hz).mp hp
  fin_cases i <;> fin_cases j
  · exact (crosses_self _ _).mpr ⟨x, hx, fun e => h (by simp [e])⟩
  · exact ⟨x, y, hx, hy, h⟩
  · exact ⟨y, x, hy, hx, fun e => h (by rw [star_dotProduct, e, star_zero])⟩
  · exact (crosses_self _ _).mpr ⟨y, hy, fun e => h (by simp [e])⟩

omit [DecidableEq I] in
theorem common_small (S : Set (Fin 2)) {x : I → ℂ} (hx : InCommon Z S x)
    (hn : x ≠ 0) (he : ¬ Crosses Z Set.univ Set.univ) :
    ∃ i : Fin 2, S ⊆ {i} := by
  by_cases h : (0 : Fin 2) ∈ S
  · refine ⟨0, ?_⟩
    intro j hj
    fin_cases j
    · exact Set.mem_singleton _
    · exfalso
      refine he ((crosses_self _ _).mpr ⟨x, ?_, hn⟩)
      intro i _
      fin_cases i
      · exact hx 0 h
      · exact hx 1 hj
  · refine ⟨1, ?_⟩
    intro j hj
    fin_cases j
    · exact (h hj).elim
    · exact Set.mem_singleton _

def PairTests (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) : Prop :=
  (Z 0 = Z 1 → B 0 = B 1) ∧
  (∀ i j, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Z j).mulVecLin →
    LinearMap.range (B i).mulVecLin ≤ LinearMap.range (B j).mulVecLin) ∧
  (Z 0 * Z 1 ≠ 0 → B 0 * B 1 ≠ 0) ∧ (HasMeet Z → HasMeet B)

theorem pair_tests_iff (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) :
    SupportTests Z B ↔ PairTests Z B := by
  constructor
  · intro h
    refine ⟨h.1 0 1, h.2.1, ?_, ?_⟩
    · exact fun hp => (product_crosses hy).mpr (h.2.2 _ _ ((product_crosses hz).mp hp))
    · exact fun hm => (meet_crosses B).mpr (h.2.2 _ _ ((meet_crosses Z).mp hm))
  · rintro ⟨eq, incl, prod, meet⟩
    by_cases h : Z 0 * Z 1 = 0
    · exact support_blocks hz hy (orthogonal_blocks hz hy h 1 1 one_pos) one_pos
    refine ⟨?_, incl, ?_⟩
    · intro i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact eq e
      · exact (eq e.symm).symm
      · rfl
    · intro S T c
      by_cases hm : HasMeet Z
      · exact crosses_weaken ((meet_crosses B).mp (meet hm)) (Set.subset_univ _) (Set.subset_univ _)
      have he := mt (meet_crosses Z).mpr hm
      obtain ⟨x, y, hx, hy', ne⟩ := c
      obtain ⟨i, hi⟩ := common_small S hx (fun e => ne (by simp [e])) he
      obtain ⟨j, hj⟩ := common_small T hy' (fun e => ne (by simp [e])) he
      exact crosses_weaken (cross_small hy (prod h) i j) hi hj

theorem pair_positive (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) :
    (∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks Z B) r) ↔ PairTests Z B :=
  (floor_positive_iff_tests hz hy).trans (pair_tests_iff hz hy)

theorem pair_failed (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hf : ¬ PairTests Z B) :
    (∀ n m, plainBlocks Z B n m ↔ m = 0) ∧
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = 0 ∧
    IsLUB (blockSlopes (plainBlocks Z B)) 0 ∧ IsLUB (eventualRates (plainBlocks Z B)) 0 ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 0) := by
  have f := mt (pair_tests_iff hz hy).mp hf
  exact ⟨support_obstruction hz hy f, support_zero_extended hz hy f, support_zero hz hy f⟩

end ArcRates
#print axioms ArcRates.product_crosses
#print axioms ArcRates.cross_small
#print axioms ArcRates.common_small
#print axioms ArcRates.PairTests
#print axioms ArcRates.pair_tests_iff
#print axioms ArcRates.pair_positive
#print axioms ArcRates.pair_failed
