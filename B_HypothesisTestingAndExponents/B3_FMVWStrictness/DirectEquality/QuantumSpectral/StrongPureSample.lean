import QuantumSpectral.StrongSelection
import QuantumSpectral.StrongUniform
import QuantumSpectral.StrongPureFrame
import QuantumSpectral.StrongVector
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder


open Set Filter Topology
variable {T : Set (Space 2)}

private theorem pure_sample_of_frame (ht : StateFamily T) (hp : PureFamily T)
    {k n a : ℕ} (hk : 0 < k) (hkn : k ≤ n+1) (ha : 0 < a)
    (P : Fin k → ↥(PureSet T))
    (hP : ∀ v ∈ PureSet T, ∃ c : Fin k → ℂ, (∀ i, ‖c i‖ ≤ a) ∧
      PureWord v n = ∑ i, c i • PureWord (P i).val n) :
    ∃ F : Set (Space 2), TestSample T F n (a^2*(n+1)^2) ∧ F.ncard ≤ n+1 := by
  let Q : Fin k → ↥T := fun i =>
    ⟨vecMulVec (P i).val (star (P i).val), (P i).property⟩
  obtain ⟨sub,ne,fin,hcard,_⟩ := ht.pick hk Q
  have bd : n+1 ≤ a^2*(n+1)^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨_,⟨sub,ne,fin,hcard.trans (hkn.trans bd),?_⟩,hcard.trans hkn⟩
  rintro f ⟨A,hA,e⟩ b hb h Y hY
  obtain ⟨v,rfl⟩ := hp Y hY
  obtain ⟨c,hc,he⟩ := hP v hY
  rw [e _ (ht.2 _ hY).1,pure_tensor]
  have hq (i : Fin k) :
      expectation (vecMulVec (PureWord (P i).val n) (star (PureWord (P i).val n))) A ≤ b := by
    have hx := h _ ⟨i,rfl⟩
    rw [e _ (ht.2 _ (Q i).property).1] at hx
    rw [← pure_tensor]
    exact hx
  apply (vector_expectation_bound (by positivity : (0:ℝ) ≤ a) hc he hA hb hq).trans
  apply mul_le_mul_of_nonneg_right _ hb
  rw [mul_comm, mul_pow, Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hkn) 2) (by positivity)

theorem pure_sample (ht : StateFamily T) (hp : PureFamily T) (n : ℕ) :
    ∃ F : Set (Space 2), TestSample T F n (4*(n+1)^2) ∧ F.ncard ≤ n+1 := by
  obtain ⟨P,hP⟩ := pure_frame ht hp n
  exact pure_sample_of_frame ht hp (pureSpan_pos ht hp n) (pureSpan_bound T n)
    (by decide : 0 < 2) P (by simpa only [Nat.cast_ofNat] using hP)

theorem compact_pure_sample (ht : StateFamily T) (hp : PureFamily T)
    (hc : IsCompact T) (n : ℕ) :
    ∃ F : Set (Space 2), TestSample T F n ((n+1)^2) ∧ F.ncard ≤ n+1 := by
  obtain ⟨P,hP⟩ := pure_frame_compact ht hp hc n
  simpa only [one_pow,one_mul] using pure_sample_of_frame ht hp
    (pureSpan_pos ht hp n) (pureSpan_bound T n) (by decide : 0 < 1) P
    (by simpa only [Nat.cast_one] using hP)

theorem pure_moving (ht : StateFamily T) (hp : PureFamily T) :
    ∃ F : ℕ → Set (Space 2),
      (∀ n, TestSample T (F n) n (4*(n+1)^2) ∧ (F n).ncard ≤ n+1) ∧
      ∀ S, StateFamily S → ∀ r : ℝ,
        Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n r) / n) atTop
          (𝓝 (strongRate S T r)) := by
  choose F hf using pure_sample ht hp
  exact ⟨F,hf,fun _ hs => sample_rate hs ht (by decide : 0 < 4) (fun n => (hf n).1)⟩

end QuantumSpectral
