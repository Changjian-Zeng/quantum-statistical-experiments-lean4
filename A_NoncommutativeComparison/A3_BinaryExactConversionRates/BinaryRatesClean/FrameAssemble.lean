import FrameData
import FrameDiscretize
import FrameBounds

noncomputable section
namespace NearForms
open Matrix QCert JointGrid CongruentForms RayForms Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

theorem frame_small {d b n : ℝ} (hd : 0 ≤ d) (h : 24 * d ≤ exp (b*n)) :
    2 * (d * (3 * exp (-(2*b*n)))) ≤ 1 / (4 * exp (n*b)) ∧
    exp (b*n) * (d * exp (-(2*b*n))) ≤ 1 := by
  have e : exp (b*n) * exp (-(2*b*n)) = (exp (b*n))⁻¹ := by
    rw [← exp_add, show b*n + -(2*b*n) = -(b*n) by ring, exp_neg]
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm n b]
    calc
      _ = 24 * d / exp (b*n) := by rw [div_eq_mul_inv, ← e]; ring
      _ ≤ 1 := (div_le_one (exp_pos _)).mpr h
  · rw [mul_left_comm, e, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem assemble_frame (h : Ordinary c g) (X : Packet L) [Nonempty X.D]
    {b C : ℝ} {n : ℕ} (good : GoodFrame c g X n b)
    (size : 24 * (Fintype.card ↥(typeSet X.D n) : ℝ) ≤ exp (b*n))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (low : ∀ i, m • (1 : Sq (symPacket X n).D) ≤ (symPacket X n).val i)
    (high : ∀ i, (symPacket X n).val i ≤ M • (1 : Sq (symPacket X n).D))
    (ratio : 2 * M / m ≤ exp (C*n)) : Near c g n b b C := by
  have : Nonempty (symPacket X n).D := (type_nonempty X.D n).to_subtype
  obtain ⟨J, inst, t, x, ht, unit, norm, mass⟩ := finite_frame X.D n
  choose f hf using fun i => good (x i) (unit i)
  let δ := 3 * exp (-(2*b*n))
  have hd : 0 ≤ δ := by unfold δ; positivity
  let γ := ∑ i, t i * δ
  have hg : 0 ≤ γ := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) hd
  have den : 0 < 1 + γ := by positivity
  have bounds := gram_normalize f (fun i => RayForms.effect (pureCoord n (x i))) t ht hd norm
    (fun i => (hf i).1) (fun i => (hf i).2.1)
  obtain ⟨small, value⟩ := frame_small (Nat.cast_nonneg _) size
  refine gram_near h (symPacket X n) hm hM low high ratio f (fun i => t i / (1 + γ))
    (fun i => div_nonneg (ht i) den.le) bounds.1 (bounds.2.trans ?_) ?_
  · refine smul_le_smul_of_nonneg_right ?_ (show (0 : Sq (symPacket X n).D) ≤ 1 from zero_le_one)
    rw [← Finset.sum_mul, mass]
    exact small
  · have cmp (i : J) : t i / (1 + γ) * (f i).val c g ≤
        t i * (exp (-(2*b*n)) * symRadius c g (symPacket X n)) :=
      mul_le_mul (div_le_self (ht i) (le_add_of_nonneg_right hg)) (hf i).2.2
        ((f i).nn_val h) (ht i)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => cmp i) (exp_pos _).le).trans ?_
    rw [← Finset.sum_mul, mass]
    simp only [← mul_assoc] at value ⊢
    exact mul_le_of_le_one_left (sym_nonneg h _) value

end NearForms
#print axioms NearForms.frame_small
#print axioms NearForms.assemble_frame
