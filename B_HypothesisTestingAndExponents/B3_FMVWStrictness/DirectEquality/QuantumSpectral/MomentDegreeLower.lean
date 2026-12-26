import QuantumSpectral.MomentDegree
import QuantumSpectral.MomentLower
import QuantumSpectral.UnitaryGroupPower
import QuantumSpectral.OrbitDual

/-! Exact representation alone forces the samples to span the full orbit. -/
namespace QuantumSpectral
open Matrix Set ZeroInterDuality

/-- A form vanishing on all sample points vanishes on every unitary matrix:
translate a positively weighted point to the desired matrix. -/
theorem exact_samples_lower {m n k : ℕ} {U : Fin k → Matrix.unitaryGroup (Fin m) ℂ}
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (ex : ∀ p : Space m → ℂ, Homogeneous n p → ∃ f, Trial m n f ∧
      ∀ X : Space m, f (X*Xᴴ) = ∑ i, w i * ‖p (X * (U i).val)‖^2) :
    Nat.multichoose (m^2) n ≤ k := by
  classical
  have pos : ∃ i, 0 < w i := by
    by_contra! h
    have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    exact zero_lt_one.not_ge (ht.symm.trans_le hn)
  obtain ⟨i,hi⟩ := pos
  let g (j : Fin k) := matTensorPow (U j).val n
  let F := Finset.univ.image g
  rw [← word_degree_eq, ← unitaryPowers_span]
  refine (sample_lower F ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin k)))
  rintro V hv _ ⟨Z,rfl⟩
  let p := evalWord n V
  have hp : Homogeneous n p := (homogeneous_iff _).mpr ⟨V, fun _ => rfl⟩
  obtain ⟨f,_,hf⟩ := ex p hp
  have van (j : Fin k) : p (U j).val = 0 :=
    hv _ (Finset.mem_image_of_mem g (Finset.mem_univ j))
  have h0 : f 1 = 0 := by
    simpa [van] using hf 1
  let A := Z.val * (U i).valᴴ
  have left : (U i).valᴴ * (U i).val = 1 := (U i).property.1
  have act : A * (U i).val = Z.val := by
    unfold A
    rw [Matrix.mul_assoc, left, Matrix.mul_one]
  have unit : A * Aᴴ = 1 := by
    have adj : Aᴴ = (U i).val * Z.valᴴ := by
      unfold A
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [adj, ← Matrix.mul_assoc, act]
    exact Z.property.2
  have h := hf A
  rw [unit, h0] at h
  have le := Finset.single_le_sum (f := fun j => w j * ‖p (A * (U j).val)‖^2)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [← h, act] at le
  have hz : ‖p Z.val‖^2 ≤ 0 := nonpos_of_mul_nonpos_right le hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

end QuantumSpectral
