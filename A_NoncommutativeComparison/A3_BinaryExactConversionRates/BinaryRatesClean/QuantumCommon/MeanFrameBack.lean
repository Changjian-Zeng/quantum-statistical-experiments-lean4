import QuantumCommon.MeanFrameActive

/-! The physical masses determine the matching uniquely. Thus reverse
conversion of the original pair and reverse conversion of its labeled
pure states are equivalent for the very same reverse channel. -/
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1700000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {a b : I → ℝ} {c d : J → ℝ} {s : ℝ}

theorem frame_mass_ratio {a b c d x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : a*x = c*y) (h₂ : b*x = d*y) :
    b/(a+b) = d/(c+d) := by
  calc
    _ = b*x/((a+b)*x) := (mul_div_mul_right b (a+b) hx.ne').symm
    _ = d*y/((c+d)*y) := by rw [add_mul,add_mul,h₁,h₂]
    _ = _ := mul_div_mul_right d (c+d) hy.ne'

theorem frame_backward_iff (U : CPTPMap J I) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (es : commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s)
    (e : I ≃ J) (he : ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i)) :
    U.apply (pairField W c) = pairField V a ∧ U.apply (pairField W d) = pairField V b ↔
      ∀ i, U.apply (framePure W (e i)) = framePure V i := by
  have hU := frame_active_iff U hw hv hc hd ha hb hy hx hz hu hs
  constructor
  · rintro ⟨ec,ed⟩
    obtain ⟨f,hf⟩ := hU.mp ⟨ec,ed,es.symm⟩
    intro i
    have h₁ := frame_mass_ratio (colMass_pos hv i) (colMass_pos hw (e i)) (he i).1 (he i).2
    have h₂ := frame_mass_ratio (colMass_pos hw (e i)) (colMass_pos hv (f (e i)))
      (hf (e i)).1 (hf (e i)).2.1
    have hfi : f (e i) = i := hu (h₁.trans h₂).symm
    rw [(hf (e i)).2.2,hfi]
  · intro h
    have hr : ∀ j, c j * colMass W j = a (e.symm j) * colMass V (e.symm j) ∧
        d j * colMass W j = b (e.symm j) * colMass V (e.symm j) ∧
        U.apply (framePure W j) = framePure V (e.symm j) := by
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [e.symm_apply_apply]
      exact ⟨(he i).1.symm,(he i).2.symm,h i⟩
    have hg := hU.mpr ⟨e.symm,hr⟩
    exact ⟨hg.1,hg.2.1⟩

theorem frame_reverse_exact_iff (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (es : commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s)
    (e : I ≃ J) (he : ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i)) :
    Exact (binaryRows (pairField W c) (pairField W d)) (binaryRows (pairField V a) (pairField V b)) ↔
      Exact (fun i => framePure W (e i)) (framePure V) := by
  apply exists_congr
  intro U
  exact (binary_joint_iff U.toLinearMap _ _ _ _).trans
    (frame_backward_iff U hv hw ha hb hc hd hx hy hu hz hs es e he)

end QuantumCommon
