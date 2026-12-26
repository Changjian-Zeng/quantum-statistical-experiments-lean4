import CoverField

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {ρ : PartitionOfUnity K ℝ segment} {T : K → Sector I O} {t v : ℝ}

omit [DecidableEq O] in
theorem combine_common (q : ∀ i, ρ i t ≠ 0 → Active X Y U V (T i) v h r t) :
    ∀ k,
      Piece X Y ((combine ρ T).D.up k t) ((combine ρ T).A.up k t) ((combine ρ T).B.up k t) ∧
      Piece X Y ((combine ρ T).D.down k t) ((combine ρ T).A.down k t) ((combine ρ T).B.down k t) := by
  rintro ⟨i,z⟩
  by_cases d : ρ i t = 0
  · simp only [combine,merge,d,zero_smul]
    exact ⟨Piece.zero,Piece.zero⟩
  obtain ⟨a,b⟩ := (q i d).common z
  exact ⟨a.smul (ρ.nonneg i t),b.smul (ρ.nonneg i t)⟩

omit [DecidableEq O] in
theorem combine_cap (ht : t ∈ segment) (q : ∀ i, ρ i t ≠ 0 → Active X Y U V (T i) v h r t) :
    (r+r+r) • (1 : Matrix I I ℂ) ≤
      1 - ∑ z, ((combine ρ T).D.up z t + (combine ρ T).D.down z t) := by
  let C := (r+r+r) • (1 : Matrix I I ℂ)
  let u (i : K) := ∑ z, ((T i).D.up z t + (T i).D.down z t)
  have a (i : K) : (ρ i t) • C ≤ (ρ i t) • (1-u i) := by
    by_cases d : ρ i t = 0
    · simp [d]
    exact smul_le_smul_of_nonneg_left (q i d).cap (ρ.nonneg i t)
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,partition_sum _ ht,one_smul] at e
  change C ≤ 1 - ∑ z : Σ i, (T i).J, (ρ z.1 t • (T z.1).D.up z.2 t + ρ z.1 t • (T z.1).D.down z.2 t)
  rw [Fintype.sum_sigma]
  simp only [← smul_add,← Finset.smul_sum]
  exact e

omit [DecidableEq O] in
theorem Active.reduce {T : Sector I O} {r' : ℝ} (a : Active X Y U V T v h r t) (b : r' ≤ r) :
    Active X Y U V T v h r' t := by
  exact ⟨a.common,(smul_le_smul_of_nonneg_right (add_le_add (add_le_add b b) b)
    (zero_le_one : (0:Matrix I I ℂ) ≤ 1)).trans a.cap,a.left,a.right⟩

end FlagSplice
