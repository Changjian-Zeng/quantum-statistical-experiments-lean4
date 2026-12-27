import NxSelectRecord

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

variable {O : Type} [Fintype O] [DecidableEq O] 

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))


omit [Fintype D] in
theorem select_slots_mono [Nonempty D] {S T : Sx} {A : Sq W} (h : S ⊆ T)
    (ha : SlotsOn S A) : SlotsOn T A := by
  obtain ⟨z⟩ := ‹Nonempty D›
  obtain ⟨B,rfl⟩ := (degree_slots S A).mp ha
  exact (degree_slots T _).mpr ⟨_,(slotCut_fix z h B).symm⟩

omit [Fintype D] in
theorem select_slots_mix {S : Sx} {A B : Sq W} (ha : SlotsOn S A) (hb : SlotsOn S B)
    (c : ℝ) : SlotsOn S (A + c • B) := by
  obtain ⟨Y,rfl⟩ := (degree_slots S A).mp ha
  obtain ⟨Z,rfl⟩ := (degree_slots S B).mp hb
  refine (degree_slots S _).mpr ⟨Y + (c:ℂ) • Z,?_⟩
  rw [slotEmbed_add,slotEmbed_smul,Complex.coe_smul]

omit [Fintype D] in
theorem select_test_slots [Nonempty D] (A : Sx × Sx → Sq W)
    (hs : ∀ x ∈ countPairs univ (K/3) g, SlotsOn x.2 (A x))
    (J : Js) (i : Is J) : SlotsOn J.val (SelectTest K g b r A J.val i) := by
  have h1 : SlotsOn J.val (1 : Sq W) := (degree_slots _ _).mpr ⟨_,(slotEmbed_one _).symm⟩
  rcases i with (_ | ⟨i,t⟩)
  · exact h1
  have hh : countPairs J.val (K/3) g ⊆ countPairs univ (K/3) g := by
    rw [count_filter (subset_univ J.val)]
    exact filter_subset _ _
  have ht := select_slots_mono (subset_union_right.trans (count_mem.mp i.property).1)
    (hs i.val (hh i.property))
  cases t
  · change SlotsOn J.val (1 - Real.exp (-r * K / 8) • (Real.exp b)⁻¹ • A i.val)
    rw [sub_eq_add_neg,smul_smul,← neg_smul]
    exact select_slots_mix h1 ht _
  change SlotsOn J.val (1 + Real.exp (-r * K / 8) • (Real.exp b)⁻¹ • A i.val)
  rw [smul_smul]
  exact select_slots_mix h1 ht _

theorem select_test_bound [Nonempty D] (h : Bx) (A : Sx × Sx → Sq W)
    (ha : ∀ x ∈ countPairs univ (K/3) g, IsSelfAdjoint (A x))
    (hn : ∀ x ∈ countPairs univ (K/3) g, ‖A x‖ ≤ Real.exp b)
    (hs : ∀ x ∈ countPairs univ (K/3) g, SlotsOn x.2 (A x))
    (hr : 0 ≤ r) (J : Js) (i : Is J) :
    let E := SelectTest K g b r A J.val i
    SlotsOn J.val E ∧ Eᴴ = E ∧ ‖E - 1‖ ≤ Real.exp (-r * K / 8) := by
  obtain ⟨hp,hb,_⟩ := h.tests.effects A ha hn hr J i
  exact ⟨select_test_slots A hs J i,(Matrix.nonneg_iff_posSemidef.mp hp).isHermitian.eq,hb⟩

end NoncommutingTargetRates
