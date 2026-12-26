import QuantumSpectral.OrderNet
import QuantumSpectral.PhaseExampleMeasure
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {K : Type} {A : K → Space m} {C : Space m}

def AtomicDom (A : K → Space m) (C : Space m) : Prop :=
  ∃ k : ℕ, ∃ p : Fin k → K, FixedDom (A ∘ p) C

theorem from_cross_net [Nonempty K] (ha : ∀ i, (A i).PosSemidef)
    {B : K → Space m} (hb : ∀ i, (B i).PosSemidef) (hc : C.PosSemidef) (s : Finset K)
    (net : ∀ y, ∃ x ∈ s, A y ≤ B x) (h : TrialMax A C) :
    ∃ p : Fin s.card → K, FixedDom (B ∘ p) C := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let p := fun i => (e i).val
  obtain ⟨y⟩ := ‹Nonempty K›
  obtain ⟨x,hx,_⟩ := net y
  have : Nonempty (Fin s.card) := ⟨e.symm ⟨x,hx⟩⟩
  refine ⟨p,(tensor_dominance (A := B ∘ p) (fun i => hb (p i)) hc).1.mp ?_⟩
  intro n f hf
  obtain ⟨z,hz⟩ := h n f hf
  obtain ⟨b,bin,yb⟩ := net z
  refine ⟨e.symm ⟨b,bin⟩,?_⟩
  simp only [Function.comp_apply,p,Equiv.apply_symm_apply]
  exact hz.trans (hf.order (ha z) (hb b) yb)

theorem from_order_net [Nonempty K] (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (s : Finset K)
    (net : ∀ y, ∃ x ∈ s, t • A y ≤ A x) (h : TrialMax A C) :
    ∃ p : Fin s.card → K, FixedDom (A ∘ p) (t • C) := by
  apply from_cross_net (A := fun x => t • A x) (fun i => (ha i).smul ht) ha (hc.smul ht) s net
  intro n f hf
  obtain ⟨i,hi⟩ := h n f hf
  refine ⟨i,?_⟩
  rw [hf.scaling hc ht,hf.scaling (ha i) ht]
  exact mul_le_mul_of_nonneg_left hi (pow_nonneg ht _)

theorem finite_interior [Nonempty K] [TopologicalSpace K] [CompactSpace K]
    (ka : Continuous A) (ha : ∀ i, (A i).PosDef) (hc : C.PosSemidef)
    (h : TrialMax A C) {t : ℝ} (ht : 0 < t) (lt : t < 1) :
    AtomicDom A (t • C) := by
  obtain ⟨s,net⟩ := finite_order_net ka ha ht lt
  exact ⟨s.card,from_order_net (fun i => (ha i).posSemidef) hc ht.le s net h⟩

theorem phase_persistent (t : ℝ) (ht : 0 < t) :
    Measured phaseFamily (phaseState 0) ∧ ¬ AtomicDom phaseFamily (t • phaseState 0) := by
  refine ⟨phase_measured,?_⟩
  rintro ⟨k,p,w,hw,dom⟩
  obtain ⟨f,hf,u,v⟩ := phase_kill p
  have h := (mixed_iff_trials (A := phaseFamily ∘ p) (fun i => phase_positive (p i))
    ((phase_positive 0).smul ht.le) hw.1).mp (dom k) f hf
  simp only [hf.scaling (phase_positive 0) ht.le, u,mul_one,Function.comp_apply,v,
    mul_zero,Finset.sum_const_zero] at h
  exact (pow_pos ht k).not_ge h

end QuantumSpectral