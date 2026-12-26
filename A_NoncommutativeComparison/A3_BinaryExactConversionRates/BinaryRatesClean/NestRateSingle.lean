import NestRatePhysical

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

theorem read_continuous {x y : M} (a : y ∈ experiment.domain (smooth x half)) :
    Continuous (fun k : Family x => readout k y) := by
  simp only [readout,fill_in _ a]
  exact ENNReal.continuous_ofReal.comp
    ((continuous_apply (⟨y,a⟩ : experiment.domain (smooth x half))).comp continuous_subtype_val)

theorem read_finite {x y : M} (a : y ∈ experiment.domain (smooth x half)) (k : Family x) :
    readout k y ≠ ⊤ := by
  rw [readout,fill_in _ a]
  exact ENNReal.ofReal_ne_top

theorem read_unit {x : M} (k : Family x) : readout k (smooth x half) = 1 := by
  have a : smooth x half ∈ experiment.domain (smooth x half) :=
    (experiment.unit (smooth x half)).property
  rw [readout,fill_in _ a]
  exact (congrArg ENNReal.ofReal k.property.1).trans ENNReal.ofReal_one

theorem family_complete {x y : M} (a : x ∈ experiment.domain (smooth x half))
    (b : y ∈ experiment.domain (smooth x half)) (hr : 0 < r) :
    ENNReal.ofReal r ≤ span R x y ↔ ∀ k : Family x, ENNReal.ofReal r * readout k y ≤ readout k x := by
  simp only [readout,fill_in _ a,fill_in _ b]
  exact experiment.evaluate (smooth x half) ⟨x,a⟩ ⟨y,b⟩ ⟨1,by rw [one_smul]; exact smooth_drop _ _⟩ hr

theorem fixed_test (ne : X 0 ≠ X 1) (h : compatible X Y) (e d : D) (hr : 0 < r) :
    ENNReal.ofReal r ≤ span R (smooth (pack hx) e) (smooth (pack hy) d) ↔
      ∀ k : Family (pack hx),
        ENNReal.ofReal r * readout k (smooth (pack hy) d) ≤ readout k (smooth (pack hx) e) := by
  have a := (smoothed_domain hx hx ne half e).mpr id
  have b := (smoothed_domain hx hy ne half d).mpr h
  have c := (smoothed_domain hx hx ne e half).mpr id
  simp only [readout,fill_in _ a,fill_in _ b]
  exact experiment.evaluate _ ⟨_,a⟩ ⟨_,b⟩ c hr

theorem single (ne : X 0 ≠ X 1) (h : compatible X Y) (hr : 0 < r) :
    ENNReal.ofReal r ≤ weakValue X (Y 0) (Y 1) ↔
      ∀ k : Family (pack hx), ENNReal.ofReal r * limitRead (readout k) (pack hy) ≤
        limitRead (readout k) (pack hx) := by
  let : CompactSpace (Family (pack hx)) := experiment.compact _
  rw [joint_value hx hy]
  exact single_iff
    (f:=fun e (k : Family (pack hx)) => readout k (smooth (pack hx) e))
    (g:=fun d (k : Family (pack hx)) => readout k (smooth (pack hy) d))
    (fun e => read_continuous ((smoothed_domain hx hx ne half e).mpr id))
    (fun d => read_continuous ((smoothed_domain hx hy ne half d).mpr h))
    (fun d => read_finite ((smoothed_domain hx hy ne half d).mpr h))
    (fun _ _ l k => (readout_law k).mono (smooth_step _ _ _ l))
    ⟨half,fun k => (read_unit k).symm ▸ zero_lt_one⟩ (fun e d _ => fixed_test hx hy ne h e d) hr

theorem weak_table (hr : 0 < r) :
    ENNReal.ofReal r ≤ weakValue X (Y 0) (Y 1) ↔ Y 0 = Y 1 ∨
      (X 0 ≠ X 1 ∧ compatible X Y ∧
        ∀ k : Family (pack hx), ENNReal.ofReal r * limitRead (readout k) (pack hy) ≤
          limitRead (readout k) (pack hx)) := by
  by_cases t : Y 0 = Y 1
  · exact iff_of_true (by rw [weak_same_top hx hy t]; exact le_top) (.inl t)
  rw [or_iff_right t]
  by_cases ne : X 0 = X 1
  · simp [weak_equal_zero hx hy ne t, ne, (ENNReal.ofReal_pos.mpr hr).not_ge]
  rw [and_iff_right ne]
  by_cases h : compatible X Y
  · rw [and_iff_right h]
    exact single hx hy ne h hr
  rw [iff_false_intro h,false_and,iff_false]
  unfold compatible at h
  obtain ⟨a,b⟩ := Classical.not_imp.mp h
  rw [weak_range_zero hx hy a b]
  exact (ENNReal.ofReal_pos.mpr hr).not_ge

end NestTensor
#print axioms NestTensor.read_continuous
#print axioms NestTensor.read_finite
#print axioms NestTensor.read_unit
#print axioms NestTensor.family_complete
#print axioms NestTensor.fixed_test
#print axioms NestTensor.single
#print axioms NestTensor.weak_table
