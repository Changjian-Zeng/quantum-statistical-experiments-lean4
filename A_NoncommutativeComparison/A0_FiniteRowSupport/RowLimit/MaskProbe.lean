import MaskSupport

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}

open PositiveCharacters (Strict)

def probe (v : Letter X) : Letter X := 1 + cut v

theorem probe_strict (v : Letter X) : Strict (probe v).x :=
  fun i => add_pos_of_pos_of_nonneg zero_lt_one ((cut v).nn i)

theorem probe_on {v : Letter X} {i : T} (hi : v.x i ≠ 0) :
    (probe v).x i = 2 := by simp [probe,cut,hi,one_add_one_eq_two]

theorem probe_off {v : Letter X} {i : T} (hi : v.x i = 0) :
    (probe v).x i = 1 := by simp [probe,cut,hi]

theorem Character.accepted_probe (hf : Character F) {v : Letter X} (hv : Accepted F v) :
    value F (probe v) = 2 := by
  have double : Strict (1+1 : Letter X).x := fun i => add_pos zero_lt_one zero_lt_one
  have two : value F (1+1) = 2 := by
    rw [← hf.one_point _ double]
    exact (hf.scalar_eq (add_pos zero_lt_one zero_lt_one)).trans one_add_one_eq_two
  have e : cut v * probe v = cut v * (1+1) := by
    ext i
    by_cases h : v.x i = 0 <;> simp [cut,probe,h]
  have r := congrArg (value F) e
  unfold Accepted at hv
  rw [hf.value_mul,hf.value_mul,hv,one_mul,one_mul,two] at r
  exact r

variable [Fintype T]

theorem probe_interval (w : Weights T) (v : Letter X) :
    meanLog w (probe v).x ∈ Set.Icc (0:ℝ) (log 2) := by
  have p (i : T) : log ((probe v).x i) ∈ Set.Icc (0:ℝ) (log 2) := by
    have h : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    by_cases e : v.x i = 0
    · rw [probe_off e,Real.log_one]
      exact ⟨le_rfl,h⟩
    rw [probe_on e]
    exact ⟨h,le_rfl⟩
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (w.pos i) (p i).1),?_⟩
  calc
    _ ≤ ∑ i, w.w i * log 2 := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (p i).2 (w.pos i))
    _ = _ := by rw [← Finset.sum_mul,w.norm,one_mul]

theorem probe_rigid {w : Weights T} {v : Letter X}
    (h : meanLog w (probe v).x = log 2) : ∀ i, w.w i ≠ 0 → v.x i ≠ 0 := by
  intro i hi he
  have p (j : T) : log ((probe v).x j) ≤ log 2 := by
    by_cases e : v.x j = 0
    · rw [probe_off e,Real.log_one]
      exact Real.log_nonneg (by norm_num)
    rw [probe_on e]
  have r : meanLog w (probe v).x < ∑ j, w.w j * log 2 := by
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (p j) (w.pos j))
      ⟨i,Finset.mem_univ _,?_⟩
    rw [probe_off he,Real.log_one]
    exact mul_lt_mul_of_pos_left (Real.log_pos (by norm_num)) (lt_of_le_of_ne (w.pos i) hi.symm)
  rw [← Finset.sum_mul,w.norm,one_mul,h] at r
  exact lt_irrefl _ r

end RowMask
