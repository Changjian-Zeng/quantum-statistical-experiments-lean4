import QuantumCommon.SharedCenter

namespace QuantumCommon
open CatalystCenterPetz Matrix
variable {h d : ℕ} {K : Experiment h d}

theorem coactive_of_product (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (i j : Fin h)
    {B : Matrix (Fin d) (Fin d) ℂ} (hb : B ∈ starGenSet K) (hn : K i * B * K j ≠ 0) :
    Coactive D i j := by
  by_contra hno
  apply hn
  let C := D.toCentralDecomp
  have hs : ∀ t, C.P t * (K i * B * K j) = 0 := by
    intro t
    by_cases hi : C.P t * K i = 0
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.zero_mul,Matrix.zero_mul]
    have hj : C.P t * K j = 0 := by
      by_contra he
      exact hno ⟨t,(CatalystCentralDecomp.mem_activeSet_iff hk C _ _).mpr hi,
        (CatalystCentralDecomp.mem_activeSet_iff hk C _ _).mpr he⟩
    have hc : C.P t * B = B * C.P t := D.P_mem_comm t B hb
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.P_comm,Matrix.mul_assoc (K i) (C.P t) B,hc,
      ← Matrix.mul_assoc,Matrix.mul_assoc,hj,Matrix.mul_zero]
  calc
    K i * B * K j = (∑ t, C.P t) * (K i * B * K j) := by rw [C.P_sum,Matrix.one_mul]
    _ = 0 := by rw [Matrix.sum_mul]; simp [hs]

theorem coactive_no_separator (D : MinimalCatalystCentralDecomp K)
    {i j : Fin h} (hij : Coactive D i j)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hq : Q ∈ starCommutant (starGenSet K))
    (hj : Q * K j = K j) (hi : Q * K i = 0) : False := by
  obtain ⟨t,hit,hjt⟩ := hij
  simp only [MinimalCatalystCentralDecomp.activeSet,CatalystCentralDecomp.activeSet,
    Finset.mem_filter,Finset.mem_univ,true_and] at hit hjt
  have h1 := D.trace_factor t (StarGen.gen j) hq
  have h2 := D.trace_factor t (StarGen.gen i) hq
  rw [Matrix.mul_assoc,hj] at h1
  rw [Matrix.mul_assoc,hi,Matrix.mul_zero,Matrix.trace_zero] at h2
  have hd : trace (D.toCentralDecomp.P t) ≠ 0 := by
    intro e
    rw [e,div_zero] at h1
    exact hjt h1
  have hn : trace (D.toCentralDecomp.P t * Q) ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_div] at h1
    exact hjt h1
  exact (div_ne_zero (mul_ne_zero hit hn) hd) h2.symm

end QuantumCommon
