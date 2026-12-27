import NxHighSplit

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

omit [Fintype D] in
theorem HighSplit.simple (u : HighSplit S s n) (E : Sq Z)
    (R : Finset (Fin n)) (A : Sq (↥R → D)) :
    (E ⊗ₖ slotEmbed R A).submatrix (u.word D) (u.word D) ∈
      degreeSpace D m (S.card+R.card) := by
  let T := S ∪ R.map u.rest
  let a : Fin s → ↥T := fun i => ⟨u.sel i,mem_union_left _ (u.left i)⟩
  let c : ↥R → ↥T := fun i => ⟨u.rest i.val,mem_union_right _ (mem_map.mpr ⟨i.val,i.property,rfl⟩)⟩
  let B := Matrix.of fun x y : ↥T → D => E (x ∘ a) (y ∘ a) * A (x ∘ c) (y ∘ c)
  have ht : T.card ≤ S.card+R.card := (card_union_le _ _).trans_eq (by rw [card_map])
  apply Submodule.subset_span
  refine ⟨T,ht,B,?_⟩
  ext x y
  have hh : (∀ j ∉ T, x j = y j) ↔ (∀ i ∉ R, x (u.rest i) = y (u.rest i)) := by
    constructor
    · intro h i hi
      exact h _ (by
        intro hj
        rcases mem_union.mp hj with hj | hj
        · exact u.right i hj
        obtain ⟨k,hk,he⟩ := mem_map.mp hj
        exact hi (u.rest.injective he ▸ hk))
    intro h j hj
    obtain ⟨i,rfl⟩ := u.other j (fun hj' => hj (mem_union_left _ hj'))
    exact h _ (fun hi => hj (mem_union_right _ (mem_map.mpr ⟨i,hi,rfl⟩)))
  change E (x ∘ u.sel) (y ∘ u.sel) * slotEmbed R A (x ∘ u.rest) (y ∘ u.rest) =
    slotEmbed T B x y
  simp only [slotEmbed,of_apply,hh,Function.comp_apply,mul_ite,mul_zero]
  rfl

omit [Fintype D] in
theorem HighSplit.degree (u : HighSplit S s n) (E : Sq Z) {K : Sq Y}
    (hk : K ∈ degreeSpace D n g) :
    (E ⊗ₖ K).submatrix (u.word D) (u.word D) ∈ degreeSpace D m (S.card+g) := by
  induction hk using Submodule.span_induction with
  | mem x h =>
    obtain ⟨R,hR,A,rfl⟩ := h
    have hh := u.simple E R A
    refine Submodule.span_mono ?_ hh
    rintro X ⟨J,hJ,hX⟩
    exact ⟨J,hJ.trans (Nat.add_le_add_left hR _),hX⟩
  | zero =>
    rw [kronecker_zero,submatrix_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [kronecker_add,submatrix_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [kronecker_smul,submatrix_smul]
    exact Submodule.smul_mem _ _ hx

end NoncommutingTargetRates
