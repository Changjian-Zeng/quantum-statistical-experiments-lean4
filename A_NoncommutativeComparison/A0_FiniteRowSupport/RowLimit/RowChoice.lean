import RowObservations
import RowOptimal
import MixtureScale.Representation

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

def PeakRule (X : Table T) (f : Table T → ℝ) :=
  ∀ p ∈ MixtureScale.J, ∀ A B : Laws X,
    readValue f (blend p A B) = max (readValue f A) (readValue f B)

def AffineRule (X : Table T) (F : Table T → ℝ) :=
  ∀ p ∈ MixtureScale.I, ∀ A B : Laws X,
    readValue F (blend p A B) = (1-p)*readValue F A + p*readValue F B

def Kind (X : Table T) (f : Table T → ℝ) :=
  PeakRule X f ∨ AffineRule X f ∨
    ∃ c : ℝ, c ≠ 0 ∧ AffineRule X (fun Y => Real.exp (c * f Y))

variable [Fintype T] (hx : shared X)
include hx

theorem blend_back (A : Laws X) {p : ℝ} (hp : p ∈ MixtureScale.J) :
    let B : Laws X := ⟨X,domain_origin hx⟩
    X ∈ domain (blend p A B).val := by
  dsimp only
  rw [blend,dite_eq_left hp]
  refine ⟨⟨?_,?_⟩,hx⟩
  · intro i j h
    funext a
    have e : p * X.row i a = p * X.row j a := congrFun h (.inr a)
    exact mul_left_cancel₀ hp.1.ne' e
  intro i j h a ha
  have e : p * X.row j a ≠ 0 := h (.inr a) (mul_ne_zero hp.1.ne' ha)
  exact right_ne_zero_of_mul e

theorem blend_positive {f : Table T → ℝ} (hf : Normalized X f)
    (A : Laws X) {p : ℝ} (hp : p ∈ MixtureScale.J) :
    0 < readValue f (blend p A ⟨X,domain_origin hx⟩) := by
  let B := blend p A (⟨X,domain_origin hx⟩ : Laws X)
  have k : X ∈ domain B.val := blend_back hx A hp
  obtain ⟨n,h⟩ := (domain_iff B.property.2).mp k
  rw [← point_word] at h
  have e := hf.mono _ (domain_origin hx) _ (domain_word hx B.property n) h
  rw [hf.unit,normalized_word hx hf B.property] at e
  by_contra! neg
  exact one_pos.not_ge (e.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg))

theorem trichotomy {f : Table T → ℝ} (hf : Stable X f) : Kind X f := by
  have r := stable_readings hx hf
  obtain ⟨M,h,ev⟩ := MixtureScale.readings r
  rcases MixtureScale.representation h with l|u|⟨_,a|⟨c,hc,w⟩⟩
  · obtain ⟨A,hA⟩ := r.zero
    let B : Laws X := ⟨X,domain_origin hx⟩
    have hp : (1/2:ℝ) ∈ MixtureScale.J := ⟨by norm_num,by norm_num⟩
    have e := l _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
    rw [ev _ ⟨hp.1.le,hp.2.le⟩,hA,min_eq_left (r.nonneg B)] at e
    exact (blend_positive hx hf.toNormalized A hp).ne' e |>.elim
  · left
    intro p hp A B
    rw [← ev _ ⟨hp.1.le,hp.2.le⟩]
    exact u _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
  · refine .inr (.inl ?_)
    intro p hp A B
    rw [← ev _ hp]
    exact a _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
  refine .inr (.inr ⟨c,hc,?_⟩)
  intro p hp A B
  have e := w _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
  rw [ev _ hp] at e
  exact e

theorem optimal_kind {Y : Table T} (hy : Y ∈ domain X) (hn : ¬ constant Y) :
    ∃ f : Table T → ℝ, Stable X f ∧ Kind X f ∧ 0 < f Y ∧
      IsGreatest (values X Y) (f Y) ∧ testRate X Y = (ENNReal.ofReal (f Y))⁻¹ := by
  obtain ⟨v,p,m,e⟩ := optimal_view hx hy hn
  exact ⟨evaluate v,eval_stable v,trichotomy hx (eval_stable v),p,m,e⟩

end RowCompare

#print axioms RowCompare.PeakRule
#print axioms RowCompare.AffineRule
#print axioms RowCompare.Kind
#print axioms RowCompare.blend_back
#print axioms RowCompare.blend_positive
#print axioms RowCompare.trichotomy
#print axioms RowCompare.optimal_kind
