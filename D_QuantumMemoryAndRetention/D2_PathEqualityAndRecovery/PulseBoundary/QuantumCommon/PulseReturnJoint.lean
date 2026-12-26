import QuantumCommon.PulseReturnCompact

noncomputable section
namespace QuantumCommon
open Filter Topology

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    [ContinuousStar E] [ProperSpace E]

theorem pulse_joint (U V : ℝ → E)
    (hU : ∀ s t, U (s+t) = U s * U t) (hV : ∀ s t, V (s+t) = V s * V t)
    (hu : ∀ s, star (U s) * U s = 1) (hv : ∀ s, star (V s) * V s = 1) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ s,
      Tendsto (fun n => U (T n+s)) atTop (𝓝 (U s)) ∧
      Tendsto (fun n => V (T n+s)) atTop (𝓝 (V s)) := by
  obtain ⟨T,hT,ht⟩ := pulse_compact (fun t => (U t,V t))
    (fun s t => Prod.ext (hU s t) (hV s t)) (fun s => Prod.ext (hu s) (hv s))
  exact ⟨T,hT,fun s => ⟨(ht s).fst_nhds,(ht s).snd_nhds⟩⟩

variable [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]

def pulseSection (A : Submodule ℝ E) (U V : ℝ → E) (s : ℝ) : Submodule ℝ E where
  carrier := {x | U s * x * V s ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change U s * (x+y) * V s ∈ A
    rw [mul_add,add_mul]
    exact A.add_mem hx hy
  smul_mem' := by
    intro r x hx
    change U s * (r • x) * V s ∈ A
    rw [mul_smul_comm,smul_mul_assoc]
    exact A.smul_mem r hx

theorem pulse_sections_recurrent (A : Submodule ℝ E) (U V : ℝ → E)
    (hU : ∀ s t, U (s+t) = U s * U t) (hV : ∀ s t, V (s+t) = V s * V t)
    (hu : ∀ s, star (U s) * U s = 1) (hv : ∀ s, star (V s) * V s = 1) :
    pulseRecurrent (pulseSection A U V) := by
  obtain ⟨T,hT,hs⟩ := pulse_joint U V hU hV hu hv
  intro g a hg hm s
  have ht := tendsto_atTop_add_const_right atTop s hT
  have hlim := ((hs s).1.mul (hg.comp ht)).mul (hs s).2
  exact A.isClosed_of_finiteDimensional.mem_of_tendsto hlim (ht.eventually hm)

end QuantumCommon
