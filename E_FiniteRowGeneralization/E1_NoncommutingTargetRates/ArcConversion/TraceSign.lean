import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace TraceHull
open Filter Topology
set_option maxHeartbeats 900000
variable {J : Type} [Fintype J] {S : Set (J → ℝ)} {d : J → ℝ}

theorem integer_parts (x : ℝ) :
    ∃ a b : ℕ, x ≤ (a:ℝ) - b ∧ (a:ℝ) - b ≤ x + 1 := by
  let m := ⌈x⌉
  have e : (m.toNat:ℝ) - ((-m).toNat:ℝ) = (m:ℝ) := by
    exact_mod_cast (show (m.toNat:ℤ) - (-m).toNat = m by omega)
  refine ⟨m.toNat,(-m).toNat,?_⟩
  rw [e]
  exact ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩

def BlockSign (S : Set (J → ℝ)) (d : J → ℝ) : Prop :=
  ∀ a b : J → ℕ, (∀ v ∈ S, ∑ i, (b i:ℝ) * v i ≤ ∑ i, (a i:ℝ) * v i) →
    ∑ i, (b i:ℝ) * d i ≤ ∑ i, (a i:ℝ) * d i

theorem real_sign (hs : ∀ v ∈ S, ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i)
    (p : BlockSign S d) {c : J → ℝ} (h : ∀ v ∈ S, 0 ≤ ∑ i, c i * v i) :
    0 ≤ ∑ i, c i * d i := by
  by_contra! neg
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ i, d i) / -(∑ i, c i * d i))
  have kn := (div_lt_iff₀ (neg_pos.mpr neg)).mp hn
  choose a b l u using fun i => integer_parts ((n:ℝ)*c i)
  have t : ∀ v ∈ S, ∑ i, (b i:ℝ)*v i ≤ ∑ i, (a i:ℝ)*v i := by
    intro v hv
    rw [← sub_nonneg,← Finset.sum_sub_distrib]
    have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h v hv)
    rw [Finset.mul_sum] at z
    apply z.trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_right (l i) (hs v hv i)
  have e := sub_nonneg.mpr (p a b t)
  rw [← Finset.sum_sub_distrib] at e
  have m : 0 ≤ (n:ℝ) * (∑ i, c i * d i) + ∑ i, d i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply e.trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (u i) (hd i)).trans_eq (by rw [add_mul,one_mul])
  linarith

end TraceHull
