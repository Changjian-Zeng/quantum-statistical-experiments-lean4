import CtTrimSide

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I J B W U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype W] [Fintype U] [DecidableEq U]

scoped notation "ByTag" => (fun {α β R : Type} [Fintype α] [DecidableEq β] [AddCommMonoid R]
    (a : α → β) (p : α → R) (u : β) => ∑ w, ite (a w = u) (p w) 0)

theorem by_tag_sum {R : Type} [AddCommMonoid R] (a : W → U) (p : W → R) :
    ∑ u, ByTag a p u = ∑ w, p w := by
  dsimp only
  rw [Finset.sum_comm]
  simp

omit [Fintype U] in
theorem trim_tagged (a : W → U) (P : W → CPMap I J) :
    ∃ Q : U → CPMap I J, (∀ u, (Q u).krausSum = ByTag a (fun w => (P w).krausSum) u) ∧
      ∀ u X, (Q u).apply X = ByTag a (fun w => (P w).apply X) u := by
  let Z : CPMap I J := ⟨0,Fin.elim0⟩
  have hz : Z.krausSum = 0 := by simp [Z,CPMap.krausSum]
  have hz' (X) : Z.apply X = 0 := by simp [Z,CPMap.apply]
  choose Q he h using fun u => trim_gather (fun w => if a w = u then P w else Z)
  refine ⟨Q,fun u => ?_,fun u X => ?_⟩
  · rw [he]
    exact sum_congr rfl fun w _ => by by_cases hw : a w = u <;> simp [hw,hz]
  rw [h]
  exact sum_congr rfl fun w _ => by by_cases hw : a w = u <;> simp [hw,hz']

theorem trim_pair_tags (a : W → U) (M : U → CPMap I J) (P : W → CPMap I J) :
    ∃ D : U → CPMap I J,
      (∑ u, (D u).krausSum) = (∑ u, (M u).krausSum) + ∑ w, (P w).krausSum ∧
      ∀ u X, (D u).apply X = (M u).apply X + ByTag a (fun w => (P w).apply X) u := by
  obtain ⟨Q,hQ,hq⟩ := trim_tagged a P
  choose D hd hd' using fun u => trim_collect (M u) (fun _ : Unit => Q u)
  refine ⟨D,?_,?_⟩
  · simp only [hd,Fintype.sum_unique,hQ,Finset.sum_add_distrib]
    rw [by_tag_sum]
  intro u X
  rw [hd',Fintype.sum_unique,hq]

omit [DecidableEq U] in
theorem trim_tag_supply (D : U → CPMap I J) (V : U → CPMap B J)
    {ξ : ℝ} (hu : ξ ≤ 1) (R : Sq I) (hr : 0 ≤ R)
    (hfull : ((1-ξ:ℝ):ℂ) • (∑ u, (D u).krausSum) + R = 1)
    (hv : ∑ u, (V u).krausSum = 1) :
    ∃ L : U → CPMap (B × I) J, (∑ u, (L u).krausSum) = 1 ∧
      ∀ u Z X, (Z : Sq B).trace = 1 →
        (L u).apply (Z ⊗ₖ X) = ((1-ξ:ℝ):ℂ) • (D u).apply X + (R*X).trace • (V u).apply Z := by
  choose L he h using fun u => trim_side (D u) (V u) hu R hr
  refine ⟨L,?_,h⟩
  simp only [he,Finset.sum_add_distrib]
  have hA (M : U → Sq I) : ∑ u, (1:Sq B) ⊗ₖ M u = (1:Sq B) ⊗ₖ ∑ u, M u := by
    ext x y
    simp [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
  have hB : ∑ u, (V u).krausSum ⊗ₖ R = (∑ u, (V u).krausSum) ⊗ₖ R := by
    ext x y
    simp [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
  rw [hA,hB,hv,← Matrix.kronecker_add,← Finset.smul_sum,hfull,Matrix.one_kronecker_one]

end CentralTargetRates
