import DirectBoundary

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {A B : Space m} {X Y : Fin 2 → Space m}

/-- The second state is the base of the Kubo-Ando mean. -/
def geometricArc (X : Fin 2 → Space m) (s : ℝ) : Space m :=
  weightedMean (X 1) (X 0) s

/-- The two means are selected before the order. The traces are not normalized. -/
def geometricBound (X Y : Fin 2 → Space m) (r : ℝ) : EReal :=
  ⨅ s ∈ Icc (0:ℝ) 1, ⨅ t ∈ Icc (0:ℝ) 1, hoeffding (geometricArc X s) (geometricArc Y t) r

theorem geometricArc_zero (X : Fin 2 → Space m) : geometricArc X 0 = X 1 :=
  weighted_zero _ _

theorem geometricArc_one (X : Fin 2 → Space m) : geometricArc X 1 = X 0 :=
  weighted_one _ _

theorem geometricArc_endpoint (X : Fin 2 → Space m) (i : Fin 2) :
    ∃ s ∈ Icc (0:ℝ) 1, geometricArc X s = X i := by
  fin_cases i
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,geometricArc_one X⟩
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,geometricArc_zero X⟩

theorem geometricArc_limit (hx : ∀ i, (X i).PosSemidef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e : ℝ => relativeArc (X 1 + e • 1) (X 0 + e • 1) s)
      (𝓝[>] (0:ℝ)) (𝓝 (geometricArc X s)) :=
  weighted_limit (hx 1) (hx 0) hs

theorem geometricArc_psd (hx : ∀ i, (X i).PosSemidef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (geometricArc X s).PosSemidef :=
  weighted_pos (hx 1) (hx 0) hs

theorem geometricArc_faithful (hx : ∀ i, (X i).PosDef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    geometricArc X s = testingArc X s :=
  (testingArc_weighted hx hs).symm

theorem geometricBound_faithful [Nonempty (Fin m)] (hx : ∀ i, (X i).PosDef)
    (hy : ∀ i, (Y i).PosDef) (r : ℝ) :
    geometricBound X Y r = x168 X Y r := by
  rw [geometricBound,x168_formula hx hy]
  refine iInf_congr fun s => iInf_congr fun hs => iInf_congr fun t => iInf_congr fun ht => ?_
  rw [geometricArc_faithful hx hs,geometricArc_faithful hy ht]

theorem petzPower_psd (ha : A.PosSemidef) (a : ℝ) : (matPosRpow A a).PosSemidef := by
  have p := posSemidef_self_mul_conjTranspose (matPosRpow A (a/2))
  rwa [(isPSD_matPosRpow ha.isHermitian _).1.eq,
    matPosRpow_mul_matPosRpow ha.isHermitian,add_halves] at p

theorem petzOverlap_nonneg (ha : A.PosSemidef) (hb : B.PosSemidef) (a : ℝ) :
    0 ≤ (matPosRpow A a * matPosRpow B (1-a)).trace.re :=
  trace_pair (petzPower_psd ha a) (petzPower_psd hb (1-a))

/-- At zero overlap the Petz term contributes positive infinity to the supremum. -/
theorem petzValue_formula (ha : A.PosSemidef) (hb : B.PosSemidef) (r : ℝ)
    {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) :
    valueAt r a (matPosRpow A a * matPosRpow B (1-a)).trace.re =
      if (matPosRpow A a * matPosRpow B (1-a)).trace.re = 0 then (⊤ : EReal)
      else (((a-1)/a * (r -
        Real.log (matPosRpow A a * matPosRpow B (1-a)).trace.re / (a-1)) : ℝ) : EReal) := by
  rcases (petzOverlap_nonneg ha hb a).eq_or_lt with e | p
  · simp [valueAt,← e]
  rw [valueAt,ite_eq_right p.not_ge,ite_eq_right p.ne']
  apply congrArg (fun z : ℝ => (z : EReal))
  have hn := h.1.ne'
  have ho : a - 1 ≠ 0 := sub_ne_zero.mpr h.2.ne
  field_simp
  ring

theorem petzOverlap_zero (r : ℝ) {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1)
    (z : (matPosRpow A a * matPosRpow B (1-a)).trace.re = 0) :
    hoeffding A B r = ⊤ := by
  apply top_unique
  unfold hoeffding
  refine le_iSup_of_le a (le_iSup_of_le h ?_)
  simp [valueAt,z]

theorem geometricArc_read (hx : ∀ i, (X i).PosSemidef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {n : ℕ} {T : Space (m^n)} (ht : T.PosSemidef) (u : ℝ)
    (h : ∀ i, scale u n * (repeated X n i * T).trace.re ≤ 1) :
    scale u n * (matTensorPow (geometricArc X s) n * T).trace.re ≤ 1 := by
  have a : geometricArc X s ∈ bareRegion {X 1,X 0} :=
    (weighted_domination (hx 1) (hx 0)).mpr ⟨geometricArc_psd hx hs,s,hs,le_rfl⟩
  let f := fun Z : Space m => (matTensorPow Z n * T).trace.re
  have hf : Trial m n f := ⟨T,ht,fun _ _ => rfl⟩
  obtain ⟨⟨Z,hZ⟩,le⟩ := a.2 n f hf
  apply (mul_le_mul_of_nonneg_left le (scale_pos u n).le).trans
  simp only [mem_insert_iff,mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl
  · exact h 1
  · exact h 0

variable (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
include hx hy

theorem geometricBound_petz (r : ℝ) :
    geometricBound X Y r =
      ⨅ s ∈ Icc (0:ℝ) 1, ⨅ t ∈ Icc (0:ℝ) 1, ⨆ a ∈ Ioo (0:ℝ) 1,
        let z := (matPosRpow (geometricArc X s) a *
          matPosRpow (geometricArc Y t) (1-a)).trace.re
        if z = 0 then (⊤ : EReal)
        else (((a-1)/a * (r - Real.log z / (a-1)) : ℝ) : EReal) := by
  unfold geometricBound hoeffding
  exact iInf_congr fun s => iInf_congr fun hs => iInf_congr fun t => iInf_congr fun ht =>
    iSup_congr fun _ => iSup_congr fun ha =>
      petzValue_formula (geometricArc_psd hx hs) (geometricArc_psd hy ht) r ha

theorem geometricArc_upper {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r ≤
      hoeffding (geometricArc X s) (geometricArc Y t) r := by
  refine cut_le fun d h => ?_
  rw [direct_lt] at h
  rw [← pair_formula (geometricArc_psd hx hs) (geometricArc_psd hy ht) o,pair_lt]
  obtain ⟨T,hT,u,hu,v,hv,l,k⟩ := h
  exact ⟨T,hT,u,hu,v,hv,
    l.mono fun n hn => geometricArc_read hx hs (hT n).2 u hn,
    k.mono fun n hn => geometricArc_read hy ht (hT n).1 v hn⟩

theorem geometricBound_upper (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r ≤ geometricBound X Y r := by
  unfold geometricBound
  exact le_iInf fun _ => le_iInf fun hs => le_iInf fun _ => le_iInf fun ht =>
    geometricArc_upper hx hy hs ht o r

theorem geometricBound_commuting
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = geometricBound X Y r := by
  apply le_antisymm (geometricBound_upper hx hy o r)
  have e : direct (repeated X) (repeated Y) o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r :=
    direct_formula X Y hx hy cx cy o r
  rw [e,geometricBound]
  refine le_iInf fun i => le_iInf fun j => ?_
  obtain ⟨s,hs,h⟩ := geometricArc_endpoint X i
  obtain ⟨t,ht,k⟩ := geometricArc_endpoint Y j
  rw [← h,← k]
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))

end QuantumSpectral

#print axioms QuantumSpectral.geometricArc
#print axioms QuantumSpectral.geometricBound
#print axioms QuantumSpectral.geometricArc_zero
#print axioms QuantumSpectral.geometricArc_one
#print axioms QuantumSpectral.geometricArc_endpoint
#print axioms QuantumSpectral.geometricArc_limit
#print axioms QuantumSpectral.geometricArc_psd
#print axioms QuantumSpectral.geometricArc_faithful
#print axioms QuantumSpectral.geometricBound_faithful
#print axioms QuantumSpectral.petzPower_psd
#print axioms QuantumSpectral.petzOverlap_nonneg
#print axioms QuantumSpectral.petzValue_formula
#print axioms QuantumSpectral.petzOverlap_zero
#print axioms QuantumSpectral.geometricArc_read
#print axioms QuantumSpectral.geometricBound_petz
#print axioms QuantumSpectral.geometricArc_upper
#print axioms QuantumSpectral.geometricBound_upper
#print axioms QuantumSpectral.geometricBound_commuting
