import QuantumCommon.BinScreen

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

private theorem covering (r x : ℝ) (hr : 0 < r) : ∃ k : ℕ, x ≤ 2^k * r := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (x/r) (by norm_num : (1:ℝ) < 2)
  exact ⟨k, ((div_lt_iff₀ hr).mp hk).le⟩

theorem binGrid (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ → ℕ, ∀ y : ℝ, y⁻¹ ≤ 2^b y * r ∧
      (r ≤ y⁻¹ → 2^b y * r ≤ 2 * y⁻¹) := by
  classical
  refine ⟨fun y => Nat.find (covering r y⁻¹ hr), fun y => ⟨Nat.find_spec (covering r y⁻¹ hr), ?_⟩⟩
  intro h
  change (2:ℝ)^(Nat.find (covering r y⁻¹ hr)) * r ≤ 2 * y⁻¹
  cases he : Nat.find (covering r y⁻¹ hr) with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ k =>
    have hl : k < Nat.find (covering r y⁻¹ hr) := by omega
    have h' := lt_of_not_ge (Nat.find_min (covering r y⁻¹ hr) hl)
    rw [pow_succ']
    linarith

omit [DecidableEq U] in
theorem binGrid_common {V : Type} [Fintype V] (d : U → ℝ) (e : V → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ (K : ℕ) (b : ℝ → ℕ) (r : ℝ), 0 < r ∧
    (∀ i, b (4*d i) + 1 ≤ K) ∧ (∀ i, b (e i) ≤ K) ∧
    (∀ i, 2^(b (4*d i)+1) * r ≤ (d i)⁻¹) ∧ (∀ i, (e i)⁻¹ ≤ 2^b (e i) * r) := by
  let r := (1 + ∑ i, 4 * d i)⁻¹
  have hr : 0 < r := inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => by have := hd i; positivity))
  obtain ⟨b,h⟩ := binGrid r hr
  refine ⟨(∑ i, (b (4*d i) + 1)) + ∑ i, b (e i), b, r, hr,
    fun i => le_add_right (single_le_sum (f := fun j => b (4*d j)+1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)),
    fun i => le_add_left (single_le_sum (f := fun j => b (e j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)), ?_, fun i => (h _).1⟩
  intro i
  have hd' := hd i
  have hu : 4*d i ≤ ∑ j, 4*d j :=
    single_le_sum (f := fun j => 4*d j) (fun j _ => mul_nonneg (by norm_num) (hd j).le)
      (mem_univ i)
  have hr' : r ≤ (4*d i)⁻¹ := inv_anti₀ (by positivity) (show 4 * d i ≤ 1 + ∑ j, 4*d j by linarith)
  have h' := (h (4*d i)).2 hr'
  rw [pow_succ', mul_assoc]
  calc
    _ ≤ 2 * (2 * (4*d i)⁻¹) := by gcongr
    _ = _ := by field_simp; norm_num

end QuantumCommon
