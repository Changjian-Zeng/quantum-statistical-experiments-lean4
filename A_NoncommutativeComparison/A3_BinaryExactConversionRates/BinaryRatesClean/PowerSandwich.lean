import TargetTest

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory ConsumerResolvent CircleLimits
set_option maxHeartbeats 1100000

variable {D E L : Type} {n k : ℕ}

def powerPack (D : Type) (n k : ℕ) : (Fin (n * k) → D) ≃ (Fin n → Fin k → D) :=
  (Equiv.arrowCongr (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)).symm
    (Equiv.refl D)).trans (Equiv.curry (Fin n) (Fin k) D)

theorem power_entry (A : Sq D) (x y : Fin (n * k) → D) :
    tensorPowerMat A (n * k) x y =
      tensorPowerMat (tensorPowerMat A k) n (powerPack D n k x) (powerPack D n k y) := by
  let e : Fin n × Fin k ≃ Fin (n * k) := finProdFinEquiv
  rw [tensorPowerMat_apply, ← e.prod_comp (fun i => A (x i) (y i)), Fintype.prod_prod_type]
  rfl

variable [Fintype D] [Fintype E]

theorem power_pairing (A : Sq D) (v : (Fin n → Fin k → D) → ℂ) :
    star (v ∘ powerPack D n k) ⬝ᵥ (tensorPowerMat A (n * k) *ᵥ (v ∘ powerPack D n k)) =
      star v ⬝ᵥ (tensorPowerMat (tensorPowerMat A k) n *ᵥ v) := by
  rw [dotProduct, dotProduct]
  refine Fintype.sum_equiv (powerPack D n k) _ _ fun x => ?_
  rw [Pi.star_apply, Function.comp_apply, Pi.star_apply]
  congr 1
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Fintype.sum_equiv (powerPack D n k) _ _ fun y => ?_
  rw [power_entry, Function.comp_apply]

theorem power_sandwich (A : Sq D) (J : Matrix (Fin k → D) E ℂ) (j : (Fin n → E) → ℂ) :
    let v := (rect J n *ᵥ j) ∘ powerPack D n k
    star v ⬝ᵥ (tensorPowerMat A (n * k) *ᵥ v) =
      star j ⬝ᵥ (tensorPowerMat (Jᴴ * tensorPowerMat A k * J) n *ᵥ j) := by
  dsimp only
  rw [power_pairing, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  change star j ⬝ᵥ (((rect J n)ᴴ * rect (tensorPowerMat A k) n * rect J n) *ᵥ j) =
    star j ⬝ᵥ (rect (Jᴴ * tensorPowerMat A k * J) n *ᵥ j)
  rw [rect_star, rect_mul, rect_mul]

theorem target_compress [Fintype L] {p : L → ℝ} {G : L → Sq D} {Z : Sq D}
    (h : TargetTest p G Z) (hk : 0 < k) (J : Matrix (Fin k → D) E ℂ) :
    TargetTest p (fun i => Jᴴ * tensorPowerMat (G i) k * J)
      (Jᴴ * tensorPowerMat Z k * J) := by
  intro m hm j
  have a := h (m * k) (Nat.mul_pos hm hk) ((rect J m *ᵥ j) ∘ powerPack D m k)
  simpa only [component, power_sandwich] using a

end TargetForms

#print axioms TargetForms.powerPack
#print axioms TargetForms.power_entry
#print axioms TargetForms.power_pairing
#print axioms TargetForms.power_sandwich
#print axioms TargetForms.target_compress
