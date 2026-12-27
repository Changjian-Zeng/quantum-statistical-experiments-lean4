import CtTrimSupport

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {I J B T W U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype W] [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
theorem trim_label_trace (P : U → CPMap I J) (hp : ∑ u, (P u).krausSum ≤ 1)
    (X : Sq I) (hx : IsQuantumState X) (u : U) :
    ((P u).apply X).trace.re ≤ 1 := by
  have h : (P u).krausSum ≤ 1 :=
    (single_le_sum (fun j _ => (branch_positive (P j)).nonneg) (mem_univ u)).trans hp
  rw [CPMap.apply_trace,Matrix.trace_mul_comm]
  apply (reserve_trace _ _ _ hx.1 h).trans
  rw [Matrix.mul_one,hx.2,Complex.one_re]

omit [Fintype U] in
theorem trim_tag_positive (a : W → U) (P : W → CPMap I J)
    (X : Sq I) (hx : IsQuantumState X) (u : U) :
    (ByTag a (fun w => (P w).apply X) u).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun w _ => ?_
  split
  · exact (P w).apply_posSemidef hx.1
  exact PosSemidef.zero

theorem trim_tag_trace (a : W → U) (P : W → CPMap I J) (hp : ∑ w, (P w).krausSum ≤ 1)
    (X : Sq I) (hx : IsQuantumState X) (u : U) :
    (ByTag a (fun w => (P w).apply X) u).trace.re ≤ 1 := by
  obtain ⟨D,hd,ha⟩ := trim_tagged a P
  rw [← ha]
  apply trim_label_trace D _ X hx u
  simp only [hd]
  rwa [by_tag_sum]

omit [Fintype U] in
theorem trim_tag_size (a : W → U) {d ξ : ℝ} (hd : 0 ≤ d)
    (hsize : Fintype.card W * d ≤ ξ) (u : U) :
    0 ≤ ByTag a (fun _ => d) u ∧ ByTag a (fun _ => d) u ≤ ξ := by
  refine ⟨sum_nonneg fun w _ => ?_,?_⟩
  · split <;> first | exact hd | exact le_rfl
  apply le_trans _ hsize
  apply le_trans (sum_le_card_nsmul _ _ d (fun w _ => ?_))
  · simp
  split <;> first | exact hd | exact le_rfl

theorem trim_tag_main_trace (a : W → U) (M : U → CPMap I J) (P : W → CPMap I J)
    (hm : (∑ u, (M u).krausSum) + (∑ w, (P w).krausSum) = 1)
    (X : Sq I) (hx : IsQuantumState X) (u : U) :
    ((M u).apply X + ByTag a (fun w => (P w).apply X) u).trace.re ≤ 1 := by
  obtain ⟨D,hd,ha⟩ := trim_pair_tags a M P
  rw [← ha]
  exact trim_label_trace D (hd.trans hm).le X hx u

theorem trim_tag_bound (a : W → U) (P Q : W → CPMap I J)
    (ρ : Sq I) (hρ : IsQuantumState ρ) (V : U → CPMap B J)
    (hv : ∑ u, (V u).krausSum = 1) (Z : Sq B) (hz : IsQuantumState Z)
    {d ξ : ℝ} (hd : 0 ≤ d) (hsize : Fintype.card W * d ≤ ξ) (hx : ξ ≤ 1)
    (F : Sq I) (hf : 0 ≤ F) (hu : F ≤ ((2*ξ:ℝ):ℂ) • (1:Sq I))
    (h : ∀ w, SplitCost ((P w).apply ρ - (Q w).apply ρ) d)
    (u : U) (L : CPTPMap J J) (A : Sq J) (ha : A.PosSemidef)
    (ht : (A + ByTag a (fun w => (P w).apply ρ) u).trace.re ≤ 1)
    (hfix : L.apply (A + ByTag a (fun w => (P w).apply ρ) u) =
      A + ByTag a (fun w => (P w).apply ρ) u) :
    TrimClose (L.apply (((1-ξ:ℝ):ℂ) • (A + ByTag a (fun w => (Q w).apply ρ) u) +
      (F*ρ).trace • (V u).apply Z)) (A + ByTag a (fun w => (P w).apply ρ) u) (4*ξ) := by
  obtain ⟨hr,hr'⟩ := trim_weight hf hu hρ
  obtain ⟨hp,hq⟩ := trim_tag_size a hd hsize u
  exact trim_post_close L (ha.add (trim_tag_positive a P ρ hρ u)) hfix ht
    ((V u).apply_posSemidef hz.1) (trim_label_trace V hv.le Z hz u)
    (hp.trans hq) hx hr hr' hp hq
    (trim_tag_cost a (fun w => (P w).apply ρ) (fun w => (Q w).apply ρ) h u)

end CentralTargetRates
