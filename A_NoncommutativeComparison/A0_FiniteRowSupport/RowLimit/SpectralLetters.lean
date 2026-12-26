import SpectralCone
import QuantumCommon.Sufficient

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists Matrix
open scoped ENNReal Classical
set_option maxHeartbeats 1500000
variable {T I : Type} [Fintype I] [DecidableEq I]

def contains (x y : I → ℝ) : Prop := ∀ i, x i ≠ 0 → y i ≠ 0

def accepts (X Y : Table T) : Prop :=
  (∀ i j, X.row i = X.row j → Y.row i = Y.row j) ∧
  (∀ i j, contains (X.row i) (X.row j) → contains (Y.row i) (Y.row j)) ∧
  (∀ a, ∃ b, letters X.row a ⊆ letters Y.row b)

omit [Fintype I] in
theorem diag_injective {x y : I → ℝ} : diagLaw x = diagLaw y ↔ x = y := by
  refine ⟨fun h => funext fun i => ?_,congrArg _⟩
  simpa [diagLaw] using congrArg (fun M => M i i) h

theorem diag_inclusion {x y : I → ℝ} :
    LinearMap.range (diagLaw x).mulVecLin ≤ LinearMap.range (diagLaw y).mulVecLin ↔
    contains x y := by
  constructor
  · intro h i hi he
    obtain ⟨w,hw⟩ := h (LinearMap.mem_range_self (diagLaw x).mulVecLin (fun _ => 1))
    change diagLaw y *ᵥ w = diagLaw x *ᵥ (fun _ => 1) at hw
    exact hi (by simpa [diagLaw,mulVec_diagonal,he] using (congrFun hw i).symm)
  rintro h _ ⟨v,rfl⟩
  refine ⟨fun i => (x i : ℂ) * v i / (y i : ℂ),?_⟩
  change diagLaw y *ᵥ _ = diagLaw x *ᵥ v
  ext i
  by_cases hx : x i = 0
  · simp [diagLaw,mulVec_diagonal,hx]
  have hy := Complex.ofReal_ne_zero.mpr (h i hx)
  simp [diagLaw,mulVec_diagonal]
  field_simp

theorem crosses_letter (X : Table T) (U V : Set T) :
    Crosses (fun t => diagLaw (X.row t)) U V ↔ ∃ a, U ∪ V ⊆ letters X.row a := by
  refine ⟨fun h => (letters_iff X.row (U ∪ V)).mp ⟨U,V,h,rfl⟩,?_⟩
  rintro ⟨a,ha⟩
  let e : X.I → ℂ := Pi.single a 1
  have he : InCommon (fun t => diagLaw (X.row t)) (U ∪ V) e := by
    intro t ht
    have hx : (X.row t a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha ht)
    refine ⟨(Pi.single a (X.row t a : ℂ)⁻¹ : X.I → ℂ),?_⟩
    change diagLaw (X.row t) *ᵥ _ = e
    ext i
    by_cases hi : i = a
    · subst i
      simp [diagLaw,mulVec_diagonal,e,hx]
    simp [diagLaw,mulVec_diagonal,e,hi]
  exact ⟨e,e,fun t ht => he t (.inl ht),fun t ht => he t (.inr ht),
    by simp [e,dotProduct,Pi.single_apply]⟩

theorem tests_accept (X Y : Table T) :
    SupportTests (fun i => diagLaw (X.row i)) (fun i => diagLaw (Y.row i)) ↔
      accepts X Y := by
  simp only [SupportTests,diag_injective,diag_inclusion,crosses_letter,accepts]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h a
    simpa using h (letters X.row a) ∅ ⟨a,by simp⟩
  rintro h S U ⟨a,ha⟩
  obtain ⟨b,hb⟩ := h a
  exact ⟨b,ha.trans hb⟩

theorem cone_iff [Fintype T] (X Y : Table T) :
    point Y ∈ cone (point X) ↔ accepts X Y := by
  rw [← tests_accept,← prepared_iff_tests (fun i => diagonal_state _ (X.nonneg i) (X.norm i))
    (fun i => diagonal_state _ (Y.nonneg i) (Y.norm i))]
  unfold Prepared
  simp only [← plain_one_iff,stochastic_eq,point_blocks,one_smul]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,Nat.succ_pos n,h.trans (by rw [succ_nsmul]; exact le_add_of_nonneg_right (base _))⟩
  rintro ⟨n,_,h⟩
  exact ⟨n,h⟩

end ListSpectrum

#print axioms ListSpectrum.contains
#print axioms ListSpectrum.accepts
#print axioms ListSpectrum.diag_injective
#print axioms ListSpectrum.diag_inclusion
#print axioms ListSpectrum.crosses_letter
#print axioms ListSpectrum.tests_accept
#print axioms ListSpectrum.cone_iff
