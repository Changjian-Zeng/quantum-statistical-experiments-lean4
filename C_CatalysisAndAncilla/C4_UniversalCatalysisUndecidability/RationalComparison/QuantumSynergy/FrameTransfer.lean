import QuantumSynergy.FrameData

noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis Matrix

variable {h n d : ℕ}

private theorem word_isometry (X : Experiment h d) (Y : Experiment h n)
    (E : Matrix (Fin d) (Fin n) ℂ) (iso : Eᴴ * E = 1)
    (lifted : ∀ i, X i = E * Y i * Eᴴ) :
    ∀ w : List (Fin h), w ≠ [] → matWordProd X w = E * matWordProd Y w * Eᴴ
  | [], hn => False.elim (hn rfl)
  | [i], _ => by rw [matWordProd_singleton, matWordProd_singleton, lifted]
  | i :: j :: w, _ => by
    rw [matWordProd_cons X, matWordProd_cons Y, lifted,
      word_isometry X Y E iso lifted (j :: w) (List.cons_ne_nil j w)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, iso, Matrix.one_mul]

theorem rect_transfer {h n d : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsPD G) (P : Fin h → Matrix (Fin n) (Fin n) ℂ) (c : Fin h → ℝ)
    (W : Matrix (Fin d) (Fin n) ℂ) (hd : 0 < d) (hn : 0 < n) (eq : Wᴴ * W = G)
    (hp : ∀ i, IsPSD (P i)) (hc : ∀ i, 0 ≤ c i)
    (old : IsValidExperiment (gramFactorExp hG P c)) :
    IsValidExperiment (RectExp W P c) ∧
    SameWords (RectExp W P c) (gramFactorExp hG P c) ∧
    (IsPairwiseNonOrthogonal (gramFactorExp hG P c) →
      IsPairwiseNonOrthogonal (RectExp W P c)) := by
  let V := psdSqrtFactor hG.isPSD
  let L := pdSqrtInv hG
  let E := W * L
  have lv : L * V = 1 := pdSqrtInv_mul_psdSqrtFactor hG
  have vl : V * L = 1 := mul_eq_one_comm.mp lv
  have ev : E * V = W := by rw [show E = W * L from rfl, Matrix.mul_assoc, lv, Matrix.mul_one]
  have iso : Eᴴ * E = 1 := by
    calc Eᴴ * E = Lᴴ * (Wᴴ * W) * L := by simp only [E, conjTranspose_mul, Matrix.mul_assoc]
      _ = Lᴴ * (Vᴴ * V) * L := by rw [eq, show Vᴴ * V = G from psdSqrtFactor_conjTranspose_mul _]
      _ = (V * L)ᴴ * (V * L) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [vl]
  have liftRow : ∀ i, RectExp W P c i = E * gramFactorExp hG P c i * Eᴴ := by
    intro i
    change (c i : ℂ) • (W * P i * Wᴴ) = E * ((c i : ℂ) • (V * P i * Vᴴ)) * Eᴴ
    rw [← ev]
    simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have tr (A : Matrix (Fin n) (Fin n) ℂ) : (E * A * Eᴴ).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, iso, Matrix.one_mul]
  have valid : IsValidExperiment (RectExp W P c) := by
    intro i
    refine ⟨IsPSD.smul_real (hc i) ((hp i).conj W), ?_⟩
    rw [liftRow, tr, (old i).2]
  have liftWord := word_isometry _ _ E iso liftRow
  refine ⟨valid, ?_, fun pair => ⟨hd, valid, ?_⟩⟩
  · intro w
    by_cases hw : w = []
    · subst w
      rw [matWordProd_nil, matWordProd_nil]
      exact ⟨fun _ => one_matrix_ne_zero hn, fun _ => one_matrix_ne_zero hd⟩
    rw [liftWord w hw]
    generalize matWordProd (gramFactorExp hG P c) w = A
    constructor
    · intro hA hz
      exact hA (by simp [hz])
    · intro hA hz
      apply hA
      calc A = (Eᴴ * E) * A * (Eᴴ * E) := by rw [iso, Matrix.one_mul, Matrix.mul_one]
        _ = Eᴴ * (E * A * Eᴴ) * E := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hz]; simp
  · intro i j
    have liftPair := liftWord [i, j] (by simp)
    simp only [matWordProd_cons, matWordProd_nil, Matrix.mul_one] at liftPair
    rw [liftPair, tr]
    exact pair.2.2 i j

end QuantumSynergy
