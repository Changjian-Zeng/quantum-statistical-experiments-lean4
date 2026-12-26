import QuantumSpectral.StrongDimension
import QuantumSpectral.StrongSample
import QuantumSpectral.StrongMoving
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology

theorem StateFamily.pick {d : ℕ} (ht : StateFamily T) (hd : 0 < d)
    (P : Fin d → ↥T) :
    range (fun i => (P i).val) ⊆ T ∧
    (range (fun i => (P i).val)).Nonempty ∧
    (range (fun i => (P i).val)).Finite ∧
    (range (fun i => (P i).val)).ncard ≤ d ∧
    StateFamily (range (fun i => (P i).val)) := by
  have sub : range (fun i => (P i).val) ⊆ T := by
    rintro _ ⟨i,rfl⟩
    exact (P i).property
  have ne : (range (fun i => (P i).val)).Nonempty := ⟨_,⟨⟨0,hd⟩,rfl⟩⟩
  refine ⟨sub,ne,finite_range _,?_,ne,fun X hx => ht.2 X (sub hx)⟩
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp)

theorem compact_sample (ht : StateFamily T) (hc : IsCompact T) (n : ℕ) :
    ∃ F : Set (Space m), TestSample T F n ((n+1)^(m^2)) := by
  obtain ⟨P,hP⟩ := wordSpan_frame hc n
  obtain ⟨sub,ne,fin,hcard,_⟩ := ht.pick (wordSpan_pos ht n) P
  have bound := wordSpan_bound T n
  refine ⟨_,sub,ne,fin,hcard.trans bound,?_⟩
  intro f hf b hb h Y hy
  obtain ⟨c,hc',he⟩ := hP Y hy
  apply (Trial.finite_majorant (P := fun i => (P i).val) (ht.2 Y hy).1
    (fun i => (ht.2 _ (P i).property).1) hc' he hf).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ ⟨i,rfl⟩)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) hb

theorem compact_moving (ht : StateFamily T) (hc : IsCompact T) :
    ∃ F : ℕ → Set (Space m), (∀ n, TestSample T (F n) n ((n+1)^(m^2))) ∧
    ∀ S, StateFamily S → ∀ r : ℝ,
      Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n r) / n) atTop
        (𝓝 (strongRate S T r)) := by
  choose F hf using compact_sample ht hc
  refine ⟨F,hf,fun S hs => moving_rate hs ht (fun n =>
    ⟨(hf n).2.1, fun Y hy => ht.2 Y ((hf n).1 hy)⟩) (fun n => (hf n).1) ?_⟩
  exact fun n => (hf n).best hs ht (by positivity)

end QuantumSpectral
