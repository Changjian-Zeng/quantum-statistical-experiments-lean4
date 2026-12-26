import QuantumCommon.GapSourcePair

/-! A positive bound for tilted weights, uniform over the closed unit interval. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

theorem gap_weight_floor {I : Type} [Fintype I] [Nonempty I]
    (w z : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
      δ ≤ w i * exp (s * z i) / (∑ j, w j * exp (s * z j)) := by
  let f := fun i => w i * exp (-|z i|)
  let g := fun i => w i * exp |z i|
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hf : 0 < f i := mul_pos (hw i) (exp_pos _)
  have hg : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => mul_pos (hw j) (exp_pos _))
    Finset.univ_nonempty
  refine ⟨_,div_pos hf hg,fun s hs j => ?_⟩
  have hz (k) : -|z k| ≤ s * z k ∧ s * z k ≤ |z k| := by
    rw [← abs_le, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  have hsum : 0 < ∑ k, w k * exp (s * z k) :=
    Finset.sum_pos (fun k _ => mul_pos (hw k) (exp_pos _)) Finset.univ_nonempty
  apply (div_le_div_iff₀ hg hsum).mpr
  refine mul_le_mul ?_ ?_ hsum.le (mul_pos (hw j) (exp_pos _)).le
  · exact (hi j (Finset.mem_univ j)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hz j).1) (hw j).le)
  · exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hz k).2) (hw k).le

theorem gap_uniform_pair {E : Type} [Fintype E] [DecidableEq E] {P Q : Matrix E E ℂ}
    (hp : P.PosDef) (hq : Q.PosDef) (hne : P * Q ≠ Q * P) :
    ∃ (v : E → E → ℂ) (w z : E → ℝ), (∀ i, ∑ t, ‖v i t‖ ^ 2 = 1) ∧
      (∀ i, 0 < w i) ∧ P = ∑ i, (w i : ℂ) • vecProj (v i) ∧
      Q = ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (v i) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∑ i, w i * exp (s * z i) = commonProfile P Q s) ∧
      (∃ i j, z i ≠ z j ∧ star (v i) ⬝ᵥ v j ≠ 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
        δ ≤ w i * exp (s * z i) / commonProfile P Q s := by
  obtain ⟨v,w,z,hv,hw,hP,hQ,hs,h⟩ := gap_source_pair hp hq hne
  let _ : Nonempty E := h.elim fun i _ => ⟨i⟩
  obtain ⟨δ,hδ,hb⟩ := gap_weight_floor w z hw
  exact ⟨v,w,z,hv,hw,hP,hQ,hs,h,δ,hδ,fun s ht i => by rw [← hs s ht]; exact hb s ht i⟩

end QuantumCommon
