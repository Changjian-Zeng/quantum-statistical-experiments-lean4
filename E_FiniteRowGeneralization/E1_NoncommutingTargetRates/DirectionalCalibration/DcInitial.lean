import DcSeed
import DcReport

namespace DirectionalCalibration
open Matrix BlockDiagMemory QuantumCommon Filter
open scoped ComplexOrder

variable {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    {X : T → Matrix I I ℂ}

theorem diag_range {p q : T → ℝ} (h : ∀ i, p i ≠ 0 → q i ≠ 0) :
    LinearMap.range (diagLaw p).mulVecLin ≤ LinearMap.range (diagLaw q).mulVecLin := by
  rintro _ ⟨v,rfl⟩
  refine ⟨fun i => (p i : ℂ) * v i / q i,?_⟩
  funext i
  rw [mulVecLin_apply,mulVecLin_apply,diagLaw,diagLaw,mulVec_diagonal,mulVec_diagonal]
  by_cases he : p i = 0
  · simp [he]
  exact mul_div_cancel₀ _ (by exact_mod_cast h i he)

theorem law_prepared (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    {p : T → (Unit ⊕ T) → ℝ} (hp : BasisLaw X p) :
    Prepared X (fun i => diagLaw (p i)) := by
  apply prepare_of_tests hx
  · intro i
    constructor
    · apply posSemidef_diagonal_iff.mpr
      intro a
      exact_mod_cast hp.1 i a
    · rw [diagLaw,trace_diagonal,← Complex.ofReal_sum,hp.2.1,Complex.ofReal_one]
  refine ⟨fun i j h => by rw [hi h],?_,?_⟩
  · intro i j he
    apply diag_range
    rintro (a|k) h
    · cases a
      exact (hp.2.2.1 j).ne'
    · exact (hp.2.2.2 j k).mpr (((hp.2.2.2 i k).mp h).trans he)
  · let z : Unit ⊕ T := .inl ()
    refine common_covers (X := X) (K := fun i => diagLaw (p i))
      (v := Pi.single z 1) ?_ ?_
    · intro he
      have := congrFun he z
      simp at this
    · intro i
      have hn : (p i z : ℂ) ≠ 0 := by exact_mod_cast (hp.2.2.1 i).ne'
      refine ⟨Pi.single z (p i z : ℂ)⁻¹,?_⟩
      rw [mulVecLin_apply,diagLaw,diagonal_mulVec_single,mul_inv_cancel₀ hn]

theorem initial_report (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : T → (Unit ⊕ T) → ℝ,
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a,p i a = 1) ∧ (∀ i, 15/16 ≤ p i (.inr i)) ∧
      (∀ i j, p i (.inr j) ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) b)
        (fun i => diagonal (fun a => (p i a : ℂ))) := by
  obtain ⟨m,hm⟩ := law_exists X
  have hp := blend_law hm (u := 1/16) (by constructor <;> norm_num)
  obtain ⟨b,hb,he⟩ := law_prepared hx hi hp
  refine ⟨b,hb,Blend m (1/16),hp.1,hp.2.1,?_,fun i j => (hp.2.2.2 i j).mp,he⟩
  intro i
  simp only [ite_true]
  linarith [hm.1 i (.inr i)]

theorem directional_report (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ p : T → (Unit ⊕ T) → ℝ,
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a,p i a = 1) ∧
      (∀ i, 1 - Real.exp (-c * n) ≤ p i (.inr i)) ∧
      (∀ i j, p i (.inr j) ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) ⌈β * n⌉₊)
        (fun i => diagonal (fun a => (p i a : ℂ))) :=
  amplify_report hx (initial_report hx hi) hβ

end DirectionalCalibration
