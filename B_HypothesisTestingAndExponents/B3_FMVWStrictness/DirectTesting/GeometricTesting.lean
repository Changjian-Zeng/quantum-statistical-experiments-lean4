import QuantumSpectral.RegMax
import QuantumSpectral.DirectFormula

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {A B : Space m} {X Y : Fin 2 → Space m}

/-- The second label is the base point of the weighted geometric mean. -/
def testingArc (X : Fin 2 → Space m) (s : ℝ) : Space m :=
  relativeArc (X 1) (X 0) s

theorem testingArc_weighted (hx : ∀ i, (X i).PosDef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    testingArc X s = weightedMean (X 1) (X 0) s :=
  (weighted_pd (hx 1) (hx 0) hs).symm

theorem testingArc_continuous (hx : ∀ i, (X i).PosDef) : Continuous (testingArc X) :=
  arc_continuous _ (reg_pd_tilt (hx 1) (hx 0)).posSemidef

theorem testing_congr (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    (matPosRpow A s * B * (matPosRpow A s)ᴴ).PosDef := by
  have i : Function.Injective (matPosRpow A s).mulVec := by
    intro v w e
    have h := congrArg (matPosRpow A (-s)).mulVec e
    have k : matPosRpow A (-s) * matPosRpow A s = 1 := by
      simpa only [neg_neg] using reg_prod ha (-s)
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,k,Matrix.one_mulVec,Matrix.one_mulVec] at h
  have h := hb.conjTranspose_mul_mul_same i
  rw [(isPSD_matPosRpow ha.isHermitian _).1.eq] at h ⊢
  exact h

theorem testing_power (ha : A.PosDef) (s : ℝ) : (matPosRpow A s).PosDef := by
  have h := testing_congr ha Matrix.PosDef.one (s/2)
  rwa [Matrix.mul_one,(isPSD_matPosRpow ha.isHermitian _).1.eq,
    matPosRpow_mul_matPosRpow ha.isHermitian,add_halves] at h

theorem testingArc_positive (hx : ∀ i, (X i).PosDef) (s : ℝ) : (testingArc X s).PosDef :=
  testing_congr (hx 1) (testing_power (reg_pd_tilt (hx 1) (hx 0)) s) (1/2)

theorem testing_trace [Nonempty (Fin m)] (ha : A.PosDef) (hb : B.PosDef) (a : ℝ) :
    0 < (matPosRpow A a * matPosRpow B (1-a)).trace.re := by
  have h := (Complex.pos_iff.mp (testing_congr ha (testing_power hb (1-a)) (a/2)).trace_pos).1
  rwa [(isPSD_matPosRpow ha.isHermitian _).1.eq, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, matPosRpow_mul_matPosRpow ha.isHermitian,add_halves] at h

theorem testingArc_read (hx : ∀ i, (X i).PosDef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {n : ℕ} {T : Space (m^n)} (ht : T.PosSemidef) (u : ℝ)
    (h : ∀ i, scale u n * (repeated X n i * T).trace.re ≤ 1) :
    scale u n * (matTensorPow (testingArc X s) n * T).trace.re ≤ 1 := by
  have a : testingArc X s ∈ bareRegion {X 1,X 0} :=
    (weighted_domination (hx 1).posSemidef (hx 0).posSemidef).mpr
      ⟨(testingArc_positive hx s).posSemidef,s,hs,(testingArc_weighted hx hs).le⟩
  let f := fun Z : Space m => (matTensorPow Z n * T).trace.re
  have hf : Trial m n f := ⟨T,ht,fun _ _ => rfl⟩
  obtain ⟨⟨Z,hZ⟩,le⟩ := a.2 n f hf
  apply (mul_le_mul_of_nonneg_left le (scale_pos u n).le).trans
  simp only [mem_insert_iff,mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl
  · exact h 1
  · exact h 0

theorem testingArc_upper (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r ≤
      hoeffding (testingArc X s) (testingArc Y t) r := by
  refine cut_le fun d h => ?_
  rw [direct_lt] at h
  rw [← pair_formula (testingArc_positive hx s).posSemidef
    (testingArc_positive hy t).posSemidef o,pair_lt]
  obtain ⟨T,hT,u,hu,v,hv,l,k⟩ := h
  exact ⟨T,hT,u,hu,v,hv,
    l.mono fun n hn => testingArc_read hx hs (hT n).2 u hn,
    k.mono fun n hn => testingArc_read hy ht (hT n).1 v hn⟩

end QuantumSpectral

#print axioms QuantumSpectral.testingArc
#print axioms QuantumSpectral.testingArc_weighted
#print axioms QuantumSpectral.testingArc_continuous
#print axioms QuantumSpectral.testing_congr
#print axioms QuantumSpectral.testing_power
#print axioms QuantumSpectral.testingArc_positive
#print axioms QuantumSpectral.testing_trace
#print axioms QuantumSpectral.testingArc_read
#print axioms QuantumSpectral.testingArc_upper
