import ArcResult

noncomputable section
namespace ArcRates
open ArcForms SlopeForms JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
open WindowBridge TernaryLift

theorem void_chart (no : ¬ HasMeet Z) (u : Charts Z) : IsEmpty u.F := by
  refine ⟨fun x => no ?_⟩
  let y : u.F → ℂ := Pi.single x (1:ℂ)
  have fix (i : Fin 2) : binFlagProj (Z i) *ᵥ (u.H *ᵥ y) = u.H *ᵥ y := by
    rw [Matrix.mulVec_mulVec,← u.range_eq,← u.factor i,
      ← Matrix.mul_assoc (u.A i * (u.A i)ᴴ),Matrix.mul_assoc (u.A i) (u.A i)ᴴ,
      u.iso,Matrix.mul_one]
  refine ⟨u.H *ᵥ y,?_,fix 0,fix 1⟩
  intro e
  have h : y = 0 := by
    rw [← Matrix.one_mulVec y,← u.hi,← Matrix.mulVec_mulVec,e,Matrix.mulVec_zero]
  have v := congrFun h x
  simp [y] at v

theorem void_ranges (no : ¬ HasMeet Z) (hnz : Z 0 * Z 1 ≠ 0) :
    (¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin) ∧
    (¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) := by
  have zero (i : Fin 2)
      (h : ∀ j, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Z j).mulVecLin) :
      Z i = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [Matrix.zero_mulVec]
    exact not_ne_iff.mp fun ne => no ⟨_,ne,arcOrbitProj_fix (h 0 ⟨_,rfl⟩),
      arcOrbitProj_fix (h 1 ⟨_,rfl⟩)⟩
  constructor
  · intro h
    exact hnz (by rw [zero 0 (by intro j; fin_cases j; exact le_rfl; exact h),Matrix.zero_mul])
  · intro h
    exact hnz (by rw [zero 1 (by intro j; fin_cases j; exact h; exact le_rfl),Matrix.mul_zero])

include hz hy

theorem void_raw (u : Charts Z) [IsEmpty u.F] :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ, 0 < k → JdRaw Z B 1 k k ρ 1 1 := by
  obtain ⟨ρ,hρ,hu,angle⟩ := private_angle (u.iso 0) (u.iso 1) (u.j_iso 0) (u.j_iso 1) u.meet
  refine ⟨ρ,hρ,hu,?_⟩
  intro k hk
  let : IsEmpty (Fin k → u.F) := ⟨fun f => isEmptyElim (f ⟨0,hk⟩)⟩
  refine ConsumerColumn.raw (k:=k) u.A u.X u.J (fcBlock B k) (fun _ => 0) 0
    (u.state hz) (fcBlock_state hy k) ?_ (exact_id _) u.iso u.j_iso
    (fun i j => (u.factor i).trans (u.factor j).symm) angle ?_ ?_ ?_ ?_ ?_
  · rw [show (fun i => u.A i * u.X i * (u.A i)ᴴ) = Z from funext (u.restore hz)]
    exact (jdOne Z).1
  · intro i
    rw [JdWeight,empty_support (u.J i) (not_nonempty_iff.mpr inferInstance),
      Matrix.zero_mul,Matrix.zero_mul,one_pow,one_smul]
    exact (u.state hz i).1.nonneg
  · intro i
    rw [Matrix.zero_mul,Matrix.zero_mul,one_smul]
    exact (fcBlock_state hy k i).1.nonneg
  · intro i
    rw [Matrix.zero_mul,sub_zero]
    exact Matrix.PosSemidef.one
  · exact fun _ => Matrix.zero_mul _
  · ext x
    exact isEmptyElim x

theorem void_unit [Nonempty G] (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (u : Charts Z) [IsEmpty u.F] (cmp : AtCompare Z B 1 1)
    {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) : EventuallyFloor (plainBlocks Z B) r := by
  have no : ¬ HasMeet Z := fun h => (not_nonempty_iff.mpr ‹IsEmpty u.F›) (u.nonempty h)
  obtain ⟨h₀,h₁⟩ := void_ranges no hnz
  obtain ⟨a,ha,h⟩ := atPhysical hz hnz h₀ h₁
  obtain ⟨ρ,hρ,hu,raw⟩ := void_raw hz hy u
  refine h (N:=1) (K:=1) (c:=1) (L:=1) hy hny cmp hρ hu le_rfl le_rfl le_rfl hr ?_ ?_
  · rw [Real.log_one,add_zero]
    exact mul_lt_of_lt_one_left (by positivity) lt
  · intro m
    refine ⟨m,le_rfl,?_⟩
    rw [Nat.mul_one,one_pow,one_mul]
    exact raw _ (by positivity)

end ArcRates
#print axioms ArcRates.void_chart
#print axioms ArcRates.void_ranges
#print axioms ArcRates.void_raw
#print axioms ArcRates.void_unit