import CtWords

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

variable {U W H : Type} [Fintype W] [Fintype H] [Fintype U] [DecidableEq U]

theorem gather_weighted (P : W → CPMap I J) {q : W → ℝ} (hq : ∀ w, 0 ≤ q w) :
    ∃ Q : CPMap I J, Q.krausSum = ∑ w, (q w : ℂ) • (P w).krausSum ∧
      ∀ X, Q.apply X = ∑ w, (q w : ℂ) • (P w).apply X := by
  choose R hr ha using fun w => trim_scale (P w) (hq w)
  obtain ⟨Q,hQ,h⟩ := trim_gather R
  exact ⟨Q,by simp_rw [hQ,hr],fun X => by simp_rw [h,ha]⟩

theorem gather_label (P : W → CPMap I J) {q : W → ℝ} (hq : ∀ w, 0 ≤ q w)
    (L : W → U) (p : T → W → ℝ) (R : T → U → Sq J)
    (hp : ∀ w i, (P w).apply (X i) = (p i w : ℂ) • R i (L w)) :
    ∃ Q : U → CPMap I J, (∑ u, (Q u).krausSum) = ∑ w, (q w : ℂ) • (P w).krausSum ∧
      ∀ u i, (Q u).apply (X i) = ((∑ w, ite (L w = u) (q w * p i w) 0 : ℝ) : ℂ) • R i u := by
  choose Q hQ h using fun u : U => gather_weighted P
    (q := fun w => ite (L w = u) (q w) 0) (fun w => by split; exact hq w; exact le_rfl)
  refine ⟨Q,?_,fun u i => ?_⟩
  · simp_rw [hQ]
    rw [sum_comm]
    simp [ite_smul]
  rw [h,Complex.ofReal_sum,Finset.sum_smul]
  refine sum_congr rfl fun w _ => ?_
  rw [hp]
  by_cases he : L w = u <;> simp only [he,ite_true,ite_false,zero_mul,Complex.ofReal_zero,zero_smul,
    Complex.ofReal_mul,smul_smul]

theorem gather_routed (P : W → H → CPMap I J) (E : W → Sq I)
    (he : ∀ w a, (P w a).krausSum = E w)
    {q : W → H → ℝ} (hq : ∀ w a, 0 ≤ q w a) (L : W → H → U)
    (p : T → W → ℝ) (R : T → U → Sq J)
    (hp : ∀ w a i, (P w a).apply (X i) = (p i w : ℂ) • R i (L w a)) :
    ∃ Q : U → CPMap I J,
      (∑ u, (Q u).krausSum) = ∑ w, ((∑ a, q w a : ℝ) : ℂ) • E w ∧
      ∀ u i, (Q u).apply (X i) =
        ((∑ a, ∑ w, ite (L w a = u) (q w a * p i w) 0 : ℝ) : ℂ) • R i u := by
  obtain ⟨Q,hQ,h⟩ := gather_label (fun r : H × W => P r.2 r.1)
    (q := fun r => q r.2 r.1) (fun r => hq _ _) (fun r => L r.2 r.1)
    (fun i r => p i r.2) R (fun r => hp r.2 r.1)
  refine ⟨Q,?_,fun u i => by simpa only [Fintype.sum_prod_type] using h u i⟩
  rw [hQ,Fintype.sum_prod_type,sum_comm]
  simp only [Complex.ofReal_sum,Finset.sum_smul,he]

end CentralTargetRates
