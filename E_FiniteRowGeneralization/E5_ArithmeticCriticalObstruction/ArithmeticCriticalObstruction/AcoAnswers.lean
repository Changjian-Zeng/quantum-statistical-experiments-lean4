import AcoMain
import AcoTBaire
import AcoTCompact
import AcoTPolynomial
import AcoTPrecision
import AcoTRational

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open Filter Topology

def CriticalQuestion (P : ℝ → ℝ → Prop) : Prop :=
  P = AnyBlock ∨ P = AllLarge ∨ P = Cat

variable {P : ℝ → ℝ → Prop} (hP : CriticalQuestion P)
include hP

theorem question_iff {u v : ℝ} (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3)) :
    P u v ↔ ¬Irrational (Real.log v / Real.log u) := by
  obtain ⟨a,b,c⟩ := classification hu hv ht
  rcases hP with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

theorem question_accept {u v : ℝ} (h : (u,v) ∈ Omega) :
    P u v ↔ Accept (u,v) := by
  obtain ⟨a,b,c⟩ := omega_bounds h
  rw [question_iff hP a (zero_lt_one.trans b) ⟨c.1.le,c.2.le⟩]
  exact not_not

theorem answer_set : {z : RatRegion | P z.val.1 z.val.2} = Yes :=
  Set.ext fun z => question_accept hP z.property.1

theorem question_density :
    Dense {z : RatRegion | P z.val.1 z.val.2} ∧ Dense {z : RatRegion | ¬P z.val.1 z.val.2} := by
  change Dense {z : RatRegion | P z.val.1 z.val.2} ∧ Dense {z : RatRegion | P z.val.1 z.val.2}ᶜ
  rw [answer_set hP]
  exact ⟨yes_density.1,no_density.1⟩

theorem finite_boolean_obstruction :
    {z : RatRegion | P z.val.1 z.val.2} ∉ finiteTests RatRegion := by
  rw [answer_set hP]
  exact no_finite_tests

theorem baire_obstruction (f : ℕ → Omega → ℝ) (hc : ∀ n, Continuous (f n))
    (g : Omega → ℝ) (hh : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (h₁ : ∀ x : Omega, RatPoint x.val → P x.val.1 x.val.2 → g x = 1)
    (h₀ : ∀ x : Omega, RatPoint x.val → ¬P x.val.1 x.val.2 → g x = 0) : False :=
  no_pointwise_extension f hc g hh
    (fun x h e => h₁ x h ((question_accept hP x.property).mpr e))
    (fun x h e => h₀ x h (mt (question_accept hP x.property).mp e))

theorem branch_count {q : ℕ} (hq : 3 ≤ q) {A : Set ℝ}
    (ha : ∀ b : ℚ, (sliceBase q,(b:ℝ)) ∈ Omega → ((b:ℝ) ∈ A ↔ P (sliceBase q) b)) :
    Nonempty (Fin (sliceCount q) ↪ ConnectedComponents A) :=
  slice_components hq fun b h => (ha b h).trans (question_accept hP h)

theorem degree_bound {ι : Type} [Fintype ι] {q : ℕ} (hq : 3 ≤ q)
    (L : ι → Polynomial ℝ) (f : (ι → SignType) → Prop)
    (ha : ∀ b : ℚ, (sliceBase q,(b:ℝ)) ∈ Omega →
      (f (fun i => SignType.sign ((L i).eval (b:ℝ))) ↔ P (sliceBase q) b)) :
    sliceCount q ≤ ∑ i, (L i).natDegree :=
  slice_degree_bound hq L f fun b h => (ha b h).trans (question_accept hP h)

theorem question_curve {t : ℝ} (ht : t ∈ Set.Icc (1/3:ℝ) (2/3)) :
    P 2 (curveZ t)⁻¹ ↔ ¬Irrational t := by
  rw [question_iff hP (by norm_num) (by positivity) (by rwa [curve_log]),curve_log]

theorem certificate_obstruction {ι : Type} [Countable ι] (K : ι → Type)
    (verify : ∀ i, ℝ → K i → Prop)
    (hp : ∀ i, (CurveBand ∩ {z | ∃ k, verify i z k}).Finite ∨
      (interior (CurveBand ∩ {z | ∃ k, verify i z k})).Nonempty)
    (he : ∀ t ∈ Set.Icc (1/3:ℝ) (2/3), (∃ i k, verify i (curveZ t) k) ↔ ¬P 2 (curveZ t)⁻¹) :
    False :=
  curve_no_certificates K verify hp fun t ht => by rw [he t ht,question_curve hP ht,not_not]

theorem precision_obstruction (run : ℕ → Bool) :
    ∃ t ∈ Set.Icc (1/3:ℝ) (2/3), WithinSteps (precisionData run) t ∧
      (P 2 (curveZ t)⁻¹ ↔ ∀ k, run k = false) := by
  obtain ⟨t,ht,h,_,ha,_⟩ := precision_reduction run
  refine ⟨t,ht,h,?_⟩
  rw [question_curve hP ht]
  exact not_not.trans ha

end ArithmeticCriticalObstruction

