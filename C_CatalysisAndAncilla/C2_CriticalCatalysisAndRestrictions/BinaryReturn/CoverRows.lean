import CoverField

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {J : K → Type} [∀ i, Fintype (J i)] {ρ : PartitionOfUnity K ℝ segment}
  {m : ∀ i, J i → ℕ} {A : ∀ i, Chart (J i) O} {t v : ℝ}

omit [DecidableEq O] in
theorem merge_moment (q : ∀ i, ρ i t ≠ 0 → RowAt (m i) (A i) U V v h t) :
    rowMoment (fun z : Σ i, J i => m z.1 z.2) (merge ρ A) v h t = 0 := by
  rw [rowMoment,Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun i _ => ?_
  have a (z : J i) :
      factor v ((m i z:ℝ)*h) * ((merge ρ A).up ⟨i,z⟩ t).trace.re +
        factor v (-(m i z:ℝ)*h) * ((merge ρ A).down ⟨i,z⟩ t).trace.re =
      ρ i t * (factor v ((m i z:ℝ)*h) * ((A i).up z t).trace.re +
        factor v (-(m i z:ℝ)*h) * ((A i).down z t).trace.re) := by
    simp only [merge,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    ring
  simp only [a,← Finset.mul_sum]
  by_cases d : ρ i t = 0
  · rw [d,zero_mul]
  exact mul_eq_zero.mpr (Or.inr (q i d).moment)

omit [DecidableEq O] in
theorem merge_image (ht : t ∈ segment) (q : ∀ i, ρ i t ≠ 0 → RowAt (m i) (A i) U V v h t) :
    center V (rowImage (fun z : Σ i, J i => m z.1 z.2) (merge ρ A) v h t) = center V U := by
  rw [rowImage,Fintype.sum_sigma,center_sum]
  calc
    _ = ∑ i, (ρ i t) • center V U := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have a (z : J i) :
          exp ((m i z:ℝ)*(v*h)) • (merge ρ A).up ⟨i,z⟩ t +
            exp (-(m i z:ℝ)*(v*h)) • (merge ρ A).down ⟨i,z⟩ t =
          ρ i t • (exp ((m i z:ℝ)*(v*h)) • (A i).up z t +
            exp (-(m i z:ℝ)*(v*h)) • (A i).down z t) := by
        simp only [merge,smul_add]
        rw [smul_comm _ (ρ i t),smul_comm (exp (-(m i z:ℝ)*(v*h))) (ρ i t)]
      simp only [a,← Finset.smul_sum,center_mul]
      by_cases d : ρ i t = 0
      · rw [d,zero_smul,zero_smul]
      exact congrArg ((ρ i t) • ·) (q i d).image
    _ = _ := by rw [← Finset.sum_smul,partition_sum _ ht,one_smul]

omit [DecidableEq O] in
theorem merge_row (ht : t ∈ segment) (q : ∀ i, ρ i t ≠ 0 → RowAt (m i) (A i) U V v h t) :
    RowAt (fun z : Σ i, J i => m z.1 z.2) (merge ρ A) U V v h t := by
  refine ⟨merge_moment q,merge_image ht q,?_,?_,?_⟩
  · rintro ⟨i,z⟩ hz e
    simp only [merge,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    by_cases d : ρ i t = 0
    · simp [d]
    rw [(q i d).balance z hz e]
    ring
  · rintro e ⟨i,z⟩ hz
    simp only [merge,center_mul]
    by_cases d : ρ i t = 0
    · rw [d,zero_smul]
    rw [(q i d).lower e z hz,smul_zero]
  rintro e ⟨i,z⟩ hz
  simp only [merge,center_mul]
  by_cases d : ρ i t = 0
  · rw [d,zero_smul]
  rw [(q i d).upper e z hz,smul_zero]

omit [DecidableEq O] in
theorem local_rows {m : K → ℕ} {A : Chart K O} (g : ∀ t ∈ segment, RowAt m A U V (s t) h t) :
    LocalRows s h m A U V := by
  have a : (0:ℝ) ∈ segment := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ segment := ⟨zero_le_one,le_rfl⟩
  refine ⟨fun t ht => (g t ht).moment,?_,fun t ht => (g t ht).image,
    fun i hi => ⟨(g 0 a).lower rfl i hi,(g 1 b).upper rfl i hi⟩⟩
  intro i hi t ht
  exact (g t (by rcases ht with rfl|rfl; exact a; exact b)).balance i hi ht

end FlagSplice
