import TiltPartition

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000

variable {K : Type} [Fintype K] {ρ : PartitionOfUnity K ℝ segment}
  {s h z b δ : ℝ} {i : K} {n : ℕ}

instance (z : ℝ) (j k : Fin (n+1)) : Decidable (jump z j k) := by
  unfold jump
  infer_instance

def send (ρ : PartitionOfUnity K ℝ segment) (i : K) (z : ℝ) (j k : Fin (n+1)) :=
  if jump z j k then wt ρ i n j.val else 0

omit [Fintype K] in
theorem send_pos (ρ : PartitionOfUnity K ℝ segment) (i : K) (z : ℝ) (j k : Fin (n+1)) :
    0 ≤ send ρ i z j k := by
  unfold send
  split
  · exact ρ.nonneg _ _
  exact le_rfl

omit [Fintype K] in
theorem send_sum {j : Fin (n+1)} (r : routes ρ i s h z b δ n j) :
    ∑ k, send ρ i z j k = wt ρ i n j.val := by
  by_cases e : wt ρ i n j.val = 0
  · simp [send,e]
  obtain ⟨k,g⟩ := (r e).1
  rw [Fintype.sum_eq_single k]
  · simp [send,g]
  intro l hl
  exact ite_eq_right fun a => hl (Fin.ext (by unfold jump at a g; omega))

omit [Fintype K] in
theorem send_bound (r : ∀ j, routes ρ i s h z b δ n j) (hn : 0 < n)
    (hb : 0 < b) (hd : 0 < δ) (k : Fin (n+1)) (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∑ j, arc a n j.val * send ρ i z j k ≤
      arc a n k.val * ((b * wt ρ i n k.val + δ) * exp ((s-a)*h)) := by
  have non : 0 ≤ arc a n k.val * ((b * wt ρ i n k.val + δ) * exp ((s-a)*h)) := by
    have hp : 0 ≤ wt ρ i n k.val := ρ.nonneg _ _
    unfold arc
    positivity
  by_cases e : ∃ j, jump z j k
  · obtain ⟨j,g⟩ := e
    rw [Fintype.sum_eq_single j]
    · rw [send,ite_eq_left g]
      by_cases m : wt ρ i n j.val = 0
      · rwa [m,mul_zero]
      have q : pass ρ i n j.val a s h z b δ := by
        rcases ha with rfl|rfl
        · exact (r j m).2.1
        exact (r j m).2.2
      unfold pass at q
      rw [after_eq g] at q
      rw [arc_eq a hn g,mul_assoc,mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_left q (exp_pos _).le
    intro l hl
    have t : ¬ jump z l k := fun v => hl (Fin.ext (by unfold jump at g v; omega))
    simp [send,t]
  push Not at e
  simpa [send,e] using non

structure Schedule (K : Type) [Fintype K] (R : K → Type) (s : K → ℝ)
    (h : ∀ i, R i → ℝ) (C : ℝ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  [inh : Nonempty J]
  w : ℝ → J → ℝ
  p : K → J → ℝ
  q : K → J → ℝ
  L : ∀ i, R i → J → J → ℝ
  positive : ∀ a j, 0 < w a j
  mass : ∀ a, ∑ j, w a j = 1
  nonneg : ∀ i k, 0 ≤ q i k
  cell : ∀ i r j k, 0 ≤ L i r j k
  total : ∀ j, ∑ i, p i j = 1
  scale : ∀ k, ∑ i, q i k ≤ C
  row : ∀ i r j, ∑ k, L i r j k = p i j
  col : ∀ a, a = 0 ∨ a = 1 → ∀ i r k,
    ∑ j, w a j * L i r j k ≤ w a k * (q i k * exp ((s i-a) * h i r))

attribute [instance] Schedule.fin Schedule.dec Schedule.inh

end AngleAssembly