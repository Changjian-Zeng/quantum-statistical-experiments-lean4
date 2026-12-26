import QuantumCommon.PeakPair
import QuantumCommon.PairedSupports

/-! Nonzero angles between two supports in a reducing summand. -/
noncomputable section
namespace QuantumCommon

open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder MatrixOrder

variable {d a : ℕ} {E P A : Matrix (Fin d) (Fin d) ℂ} {B : Matrix (Fin a) (Fin a) ℂ}
    {X S : Fin 2 → Matrix (Fin d) (Fin d) ℂ}

private theorem peak_eigen (hp : isPeakOf A P) : ∃ c : ℂ, c ≠ 0 ∧ A * P = c • P := by
  obtain ⟨_, _, c, hc, C, hA, _, hCP⟩ := hp
  exact ⟨c, hc, by rw [hA, Matrix.smul_mul, hCP]⟩

theorem peak_angle_pair [NeZero d] [NeZero a] (ha : A.PosSemidef) (hna : A ≠ 0)
    (hb : B.PosSemidef) (hnb : B ≠ 0) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, ∃ Q : Matrix (Fin a) (Fin a) ℂ,
      IsOrthProj P ∧ P ≠ 0 ∧ IsOrthProj Q ∧ Q ≠ 0 ∧
      (∀ K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ,
        K * (A ⊗ₖ B) = (A ⊗ₖ B) * K → K * (P ⊗ₖ Q) = (P ⊗ₖ Q) * K) ∧
      ∃ c e : ℂ, c ≠ 0 ∧ e ≠ 0 ∧ A * P = c • P ∧ B * Q = e • Q := by
  obtain ⟨P, hp⟩ := peak_exists ha hna
  obtain ⟨Q, hq⟩ := peak_exists hb hnb
  obtain ⟨c, hc, hA⟩ := peak_eigen hp
  obtain ⟨e, he, hB⟩ := peak_eigen hq
  exact ⟨P, Q, hp.1, hp.2.1, hq.1, hq.2.1, peak_commute hp hq, c, e, hc, he, hA, hB⟩

theorem peak_angle (hx : ∀ i, (X i).PosSemidef) (hs : layerSupport X S)
    (he : IsOrthProj E) (hc : E ∈ rowComm X) (hn : X 0 * X 1 * E ≠ 0) :
    (E * S 0 * S 1 * S 0 * E).PosSemidef ∧ E * S 0 * S 1 * S 0 * E ≠ 0 := by
  have hh : E * S 0 * S 1 * S 0 * E = (E * S 0 * S 1) * (E * S 0 * S 1)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, (hs 0).1.eq, (hs 1).1.eq, he.1.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (S 1) (S 1), layer_idem (hs 1).2.1 (hs 1).2.2,
      ← Matrix.mul_assoc]
  rw [hh]
  refine ⟨posSemidef_self_mul_conjTranspose _, ?_⟩
  intro h
  have hz := Matrix.self_mul_conjTranspose_eq_zero.mp h
  have h0 : X 0 * S 0 = X 0 := by
    simpa only [conjTranspose_mul, (hx 0).isHermitian.eq, (hs 0).1.eq] using
      congrArg Matrix.conjTranspose (hs 0).2.1
  apply hn
  calc
    _ = X 0 * (E * S 0 * S 1) * X 1 := by
      rw [← Matrix.mul_assoc (X 0) (E * S 0), ← Matrix.mul_assoc (X 0) E, ← hc 0,
        Matrix.mul_assoc E (X 0), h0, Matrix.mul_assoc (E * X 0), (hs 1).2.1, hc 0,
        Matrix.mul_assoc (X 0) E, hc 1, Matrix.mul_assoc]
    _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]

private theorem peak_support_word (hs : layerSupport X S) {c : ℂ} (hn : c ≠ 0)
    (h0 : S 0 * P = P) (h1 : S 0 * (S 1 * P) = c • P) (l : List (Fin 2)) :
    ∃ b : ℂ, b ≠ 0 ∧ ((l.map S).prod * P = b • P ∨
      (l.map S).prod * P = b • (S 1 * P)) := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, Or.inl (by simp)⟩
  | cons i l ih =>
    obtain ⟨b, hb, hw⟩ := ih
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rcases hw with hw | hw
    · rw [hw, Matrix.mul_smul]
      refine ⟨b, hb, ?_⟩
      fin_cases i
      · exact Or.inl (congrArg (fun M => b • M) h0)
      · exact Or.inr rfl
    · rw [hw, Matrix.mul_smul]
      fin_cases i
      · exact ⟨b * c, mul_ne_zero hb hn, Or.inl (by
          change b • (S 0 * (S 1 * P)) = _
          rw [h1, mul_smul])⟩
      · exact ⟨b, hb, Or.inr (by
          change b • (S 1 * (S 1 * P)) = _
          rw [← Matrix.mul_assoc, layer_idem (hs 1).2.1 (hs 1).2.2])⟩

/-- Every support word, including the empty one, has nonzero scalar
compression on the same nonzero eigenvalue layer. -/
theorem peak_angle_word (hs : layerSupport X S) (he : IsOrthProj E)
    (hc : E ∈ rowComm X) (hp : IsOrthProj P) {c : ℂ} (hn : c ≠ 0)
    (ha : (E * S 0 * S 1 * S 0 * E) * P = c • P) :
    E * P = P ∧ ∀ l : List (Fin 2), ∃ b : ℂ, b ≠ 0 ∧ P * (l.map S).prod * P = b • P := by
  have hcomm (i) : E * S i = S i * E :=
    layer_support_commute (hs i).1 he.1 (hc i) (hs i).2.1 (hs i).2.2
  have hep : E * P = P := by
    apply smul_right_injective _ hn
    change c • (E * P) = c • P
    rw [← Matrix.mul_smul, ← ha]
    simp only [← Matrix.mul_assoc, he.2]
  have ha' : S 0 * (S 1 * (S 0 * P)) = c • P := by
    rw [hcomm, Matrix.mul_assoc (S 0) E, hcomm, Matrix.mul_assoc (S 0) (S 1 * E),
      Matrix.mul_assoc (S 1) E, hcomm] at ha
    simpa only [Matrix.mul_assoc, hep] using ha
  have h0 : S 0 * P = P := by
    apply smul_right_injective _ hn
    change c • (S 0 * P) = c • P
    rw [← Matrix.mul_smul, ← ha', ← Matrix.mul_assoc, layer_idem (hs 0).2.1 (hs 0).2.2]
  rw [h0] at ha'
  have h0' : P * S 0 = P := by
    simpa only [conjTranspose_mul, hp.1.eq, (hs 0).1.eq] using congrArg Matrix.conjTranspose h0
  have h1 : P * (S 1 * P) = c • P := by
    calc
      _ = P * (S 0 * (S 1 * P)) := by rw [← Matrix.mul_assoc P (S 0), h0']
      _ = _ := by rw [ha', Matrix.mul_smul, hp.2]
  refine ⟨hep, fun l => ?_⟩
  obtain ⟨b, hb, hw⟩ := peak_support_word hs hn h0 ha' l
  rw [Matrix.mul_assoc]
  rcases hw with hw | hw
  · exact ⟨b, hb, by rw [hw, Matrix.mul_smul, hp.2]⟩
  · exact ⟨b * c, mul_ne_zero hb hn, by rw [hw, Matrix.mul_smul, h1, mul_smul]⟩

end QuantumCommon
