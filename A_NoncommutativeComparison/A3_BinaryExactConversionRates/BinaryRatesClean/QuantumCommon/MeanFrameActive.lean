import QuantumCommon.MeanFrameSimple

/-! The first row need not be faithful. It is enough that the
sum has no common zero slot. This permits both boundary rays. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1700000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {a b : I → ℝ} {c d : J → ℝ} {s : ℝ}

theorem frameField_add (V : Sq I) (a b : I → ℝ) :
    pairField V (a+b) = pairField V a + pairField V b := by
  unfold pairField
  rw [← Matrix.add_mul,← Matrix.mul_add]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem frameMatched_add {P : I → Sq J} (h : frameMatched P a b c d) :
    frameMatched P (a+b) b (c+d) d := by
  intro i j hij
  apply h i j
  intro he
  apply hij
  rw [Pi.add_apply,Pi.add_apply,add_mul,mul_add,he]

theorem frame_active_atoms (T : PositiveTP I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j)))
    (h : frameSectors T.act V W a b c d) :
    ∃ e : I ≃ J, ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i) ∧
      T.act (framePure V i) = framePure W (e i) := by
  obtain ⟨ea,eb,_⟩ := (frame_sectors_iff T.positive hw ha hb hc hd).mp h
  have eab : T.act (pairField V (a+b)) = pairField W (c+d) := by
    rw [frameField_add,map_add,ea,eb,frameField_add]
  have hm := (frame_matched_iff_sectors T.positive hw ha hb ea eb).mpr h
  have hs := (frame_matched_iff_sectors T.positive hw (fun i => (hx i).le) hb eab eb).mp
    (frameMatched_add hm)
  obtain ⟨e,he⟩ := frame_simple_atoms T hv hw hx hb hy hd hu hz hs
  refine ⟨e,fun i => ⟨?_,(he i).2⟩⟩
  have he' := (he i).1
  rw [add_mul,add_mul,(he i).2.1] at he'
  exact add_right_cancel he'

theorem frame_active_iff (T : CPTPMap I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    T.apply (pairField V a) = pairField W c ∧ T.apply (pairField V b) = pairField W d ∧
      commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s ↔
    ∃ e : I ≃ J, ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i) ∧
      T.apply (framePure V i) = framePure W (e i) := by
  let R : PositiveTP I J := ⟨T.toLinearMap,fun _ h => T.apply_posSemidef h,T.apply_trace⟩
  constructor
  · rintro ⟨ea,eb,h⟩
    exact frame_active_atoms R hv hw ha hb hc hd hx hy hu hz
      ((frame_profile_iff_sectors R hv hw ha hb hc hd ea eb hs).mp h)
  · rintro ⟨e,h⟩
    have hP : ∀ i, R.act (framePure V i) = framePure W (e i) := fun i => (h i).2.2
    have ea := frame_atoms_transfer R.act hv hw e (fun i => (h i).1) hP
    have eb := frame_atoms_transfer R.act hv hw e (fun i => (h i).2.1) hP
    refine ⟨ea,eb,(frame_profile_iff_sectors R hv hw ha hb hc hd ea eb hs).mpr ?_⟩
    apply (frame_sectors_iff R.positive hw ha hb hc hd).mpr
    refine ⟨ea,eb,?_⟩
    intro t
    unfold operatorPath
    refine frame_atoms_transfer R.act hv hw e ?_ hP
    intro i
    rw [frame_edge_scale (ha i) (hb i) (colMass_pos hv i),
      frame_edge_scale (hc (e i)) (hd (e i)) (colMass_pos hw (e i)),(h i).1,(h i).2.1]

end QuantumCommon
