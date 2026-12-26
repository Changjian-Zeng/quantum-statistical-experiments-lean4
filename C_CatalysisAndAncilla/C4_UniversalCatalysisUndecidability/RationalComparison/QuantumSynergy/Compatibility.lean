import QuantumSynergy.Decision

noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis Matrix

variable {h n d : ℕ}

private theorem trace_lift_word (X : Experiment h d) (Y : Experiment h n)
    (E : Matrix (Fin d) (Fin n) ℂ) (iso : Eᴴ * E = 1)
    (lifted : ∀ i, X i = E * Y i * Eᴴ) :
    ∀ w : List (Fin h), w ≠ [] → matWordProd X w = E * matWordProd Y w * Eᴴ
  | [], hn => False.elim (hn rfl)
  | [i], _ => by rw [matWordProd_singleton, matWordProd_singleton, lifted]
  | i :: j :: w, _ => by
    rw [matWordProd_cons X, matWordProd_cons Y, lifted,
      trace_lift_word X Y E iso lifted (j :: w) (List.cons_ne_nil j w)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, iso, Matrix.one_mul]


theorem frame_trace {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsPD G) (P : Fin h → Matrix (Fin n) (Fin n) ℂ) (c : Fin h → ℝ)
    (W : Matrix (Fin d) (Fin n) ℂ) (eq : Wᴴ * W = G)
    (w : List (Fin h)) (hw : w ≠ []) :
    (matWordProd (RectExp W P c) w).trace = (matWordProd (gramFactorExp hG P c) w).trace := by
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

  rw [trace_lift_word _ _ E iso liftRow w hw, tr]

theorem concrete_reduction {s : ℕ} (hs : 1 ≤ s) (g : Fin s → WordPair) (x : Input) (q : ℕ) :
    let L := interpret (concreteTable (fun i => (f2ProdToSO6 (g i)).mat) x)
    (Future Eq L ↔ asWord x ∉ f2ProdSubgroup g) ∧
    (Future (· ≥ ·) L ↔ asWord x ∉ f2ProdSubgroup g) ∧
    (RationalTest Eq L q ↔ asWord x ∉ f2ProdSubgroup g) ∧
    (RationalTest (· ≥ ·) L q ↔ asWord x ∉ f2ProdSubgroup g) ∧
    (RationalGap L ↔ asWord x ∈ f2ProdSubgroup g) :=
  rational_reduction hs g _ _ (concrete_spec hs g x) q

theorem same_encoding (T U : CodeTable d) :
    (∀ i a b, teq (T i a b) (U i a b) = true) ↔ experimentOfCode T = experimentOfCode U := by
  constructor
  · intro e
    funext i
    ext a b : 1
    exact congrArg (fun x : ℚ => (x : ℂ)) ((teq_iff _ _).mp (e i a b))
  · intro e i a b
    apply (teq_iff _ _).mpr
    have z : (value (T i a b) : ℂ) = (value (U i a b) : ℂ) :=
      congrArg (fun f : Experiment 6 d => f i a b) e
    exact_mod_cast z

end QuantumSynergy
