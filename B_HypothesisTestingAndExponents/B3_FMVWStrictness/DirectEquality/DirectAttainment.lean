import DirectGeometric
import QuantumSpectral.FarThresholdCompact

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius

variable {m : ℕ} {A B C D : Space m} {X Y : Fin 2 → Space m} {S T : Set (Space m)}

/-- Compactness here only needs positive semidefiniteness, including the zero operator. -/
theorem petzRegion_compact (ne : S.Nonempty) (cs : IsCompact S)
    (ps : ∀ A ∈ S, A.PosSemidef) : IsCompact (bareRegion S) := by
  have e : bareRegion S = (fun X : Space m => X * Xᴴ) '' hull (gramSet S) := by
    ext G
    constructor
    · rintro ⟨hg,tr⟩
      obtain ⟨X,hx⟩ := gram_root hg
      refine ⟨X,(gram_hull ne cs ps).mpr ?_,hx⟩
      rwa [hx]
    · rintro ⟨X,hx,rfl⟩
      exact ⟨posSemidef_self_mul_conjTranspose _,(gram_hull ne cs ps).mp hx⟩
  rw [e]
  apply (polynomial_hull_compact (compact_grams cs ps)).image
  simp only [← Matrix.star_eq_conjTranspose]
  exact continuous_id.mul continuous_id.star

theorem petzPair_lower (hs : ∀ A ∈ S, A.PosSemidef) (ht : ∀ B ∈ T, B.PosSemidef)
    (r : ℝ) :
    LowerSemicontinuousOn (fun p : Space m × Space m => hoeffding p.1 p.2 r) (S ×ˢ T) := by
  intro p hp c hc
  obtain ⟨d,hc',hd⟩ := EReal.exists_between_coe_real hc
  simp only [hoeffding,lt_iSup_iff,exists_prop] at hd
  obtain ⟨a,ha,lt⟩ := hd
  have co := pair_moment_continuous hs ht d r ha p hp
  have h := (valueAt_iff _ _ _ _ ha.1).mp lt
  filter_upwards [co.eventually_lt_const h] with z hz
  apply hc'.trans
  simp only [hoeffding,lt_iSup_iff,exists_prop]
  exact ⟨a,ha,(valueAt_iff _ _ _ _ ha.1).mpr hz⟩

theorem petzTrial_order (ha : A.PosSemidef) (hc : C.PosSemidef) (h : A ≤ C)
    {n : ℕ} {P : Space (m^n)} (hp : P.PosSemidef) (u : ℝ)
    (k : scale u n * (matTensorPow C n * P).trace.re ≤ 1) :
    scale u n * (matTensorPow A n * P).trace.re ≤ 1 := by
  let f := fun Z : Space m => (matTensorPow Z n * P).trace.re
  have hf : Trial m n f := ⟨P,hp,fun _ _ => rfl⟩
  exact (mul_le_mul_of_nonneg_left (hf.order ha hc h) (scale_pos u n).le).trans k

theorem petzPair_antitone (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) (ac : A ≤ C) (bd : B ≤ D) (r : ℝ) :
    hoeffding C D r ≤ hoeffding A B r := by
  rw [← pair_formula hc hd false,← pair_formula ha hb false]
  refine cut_le fun d h => ?_
  rw [pair_lt] at h ⊢
  obtain ⟨P,hP,u,hu,v,hv,l,k⟩ := h
  exact ⟨P,hP,u,hu,v,hv,
    l.mono fun n hn => petzTrial_order ha hc ac (hP n).2 u hn,
    k.mono fun n hn => petzTrial_order hb hd bd (hP n).1 v hn⟩

theorem geometricArc_compact (hx : ∀ i, (X i).PosSemidef) :
    IsCompact (bareRegion {X 1, X 0}) := by
  apply petzRegion_compact (insert_nonempty _ _) ((finite_singleton _).insert _).isCompact
  intro A hA
  simp only [mem_insert_iff,mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · exact hx 1
  · exact hx 0

theorem geometricArc_mem (hx : ∀ i, (X i).PosSemidef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    geometricArc X s ∈ bareRegion {X 1, X 0} :=
  (weighted_domination (hx 1) (hx 0)).mpr ⟨geometricArc_psd hx hs,s,hs,le_rfl⟩

variable (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
include hx hy

/-- The arcs need not be continuous at the endpoints. Minimize over the compact
order regions first, then pass to means which dominate the minimizing pair. -/
theorem geometricBound_best (r : ℝ) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      geometricBound X Y r = hoeffding (geometricArc X s) (geometricArc Y t) r := by
  let S := bareRegion {X 1, X 0}
  let T := bareRegion {Y 1, Y 0}
  have ne : (S ×ˢ T).Nonempty :=
    ⟨(geometricArc X 0,geometricArc Y 0),geometricArc_mem hx (left_mem_Icc.mpr zero_le_one),
      geometricArc_mem hy (left_mem_Icc.mpr zero_le_one)⟩
  have ps : ∀ A ∈ S, A.PosSemidef := fun _ h => h.1
  have pt : ∀ B ∈ T, B.PosSemidef := fun _ h => h.1
  obtain ⟨⟨A,B⟩,hAB,least⟩ := LowerSemicontinuousOn.exists_isMinOn ne
    ((geometricArc_compact hx).prod (geometricArc_compact hy)) (petzPair_lower ps pt r)
  obtain ⟨ha,s,hs,le⟩ := (weighted_domination (hx 1) (hx 0)).mp hAB.1
  obtain ⟨hb,t,ht,ge⟩ := (weighted_domination (hy 1) (hy 0)).mp hAB.2
  refine ⟨s,hs,t,ht,le_antisymm ?_ ?_⟩
  · unfold geometricBound
    exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))
  · apply (petzPair_antitone ha hb (geometricArc_psd hx hs) (geometricArc_psd hy ht) le ge r).trans
    unfold geometricBound
    refine le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv => ?_
    have l := least (show (geometricArc X u,geometricArc Y v) ∈ S ×ˢ T from
      ⟨geometricArc_mem hx hu,geometricArc_mem hy hv⟩)
    exact l

theorem geometricBound_attained (r : ℝ) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, ∀ o,
      geometricBound X Y r =
        pairRate (matTensorPow (geometricArc X s)) (matTensorPow (geometricArc Y t)) o r := by
  obtain ⟨s,hs,t,ht,e⟩ := geometricBound_best hx hy r
  exact ⟨s,hs,t,ht,fun o => e.trans
    (pair_formula (geometricArc_psd hx hs) (geometricArc_psd hy ht) o r).symm⟩

theorem geometricBound_pair (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = geometricBound X Y r ↔
      ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        pairRate (matTensorPow (geometricArc X s)) (matTensorPow (geometricArc Y t)) o r =
          direct (repeated X) (repeated Y) o r := by
  constructor
  · intro e
    obtain ⟨s,hs,t,ht,h⟩ := geometricBound_attained hx hy r
    exact ⟨s,hs,t,ht,(e.trans (h o)).symm⟩
  rintro ⟨s,hs,t,ht,h⟩
  apply le_antisymm (geometricBound_upper hx hy o r)
  rw [← h,geometricBound,pair_formula (geometricArc_psd hx hs) (geometricArc_psd hy ht)]
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))

theorem geometricBound_cut (d r : ℝ) :
    (d:EReal) < geometricBound X Y r ↔
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ a ∈ Ioo (0:ℝ) 1,
        Real.exp (a*d+(1-a)*r) * (matPosRpow (geometricArc X s) a *
          matPosRpow (geometricArc Y t) (1-a)).trace.re < 1 := by
  constructor
  · intro h s hs t ht
    have k : (d:EReal) < hoeffding (geometricArc X s) (geometricArc Y t) r := by
      refine h.trans_le ?_
      unfold geometricBound
      exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))
    simp only [hoeffding,lt_iSup_iff,exists_prop] at k
    obtain ⟨a,ha,lt⟩ := k
    exact ⟨a,ha,(valueAt_iff _ _ _ _ ha.1).mp lt⟩
  intro h
  obtain ⟨s,hs,t,ht,e⟩ := geometricBound_best hx hy r
  obtain ⟨a,ha,lt⟩ := h s hs t ht
  rw [e]
  simp only [hoeffding,lt_iSup_iff,exists_prop]
  exact ⟨a,ha,(valueAt_iff _ _ _ _ ha.1).mpr lt⟩

theorem geometricBound_gap (u : EReal) (r : ℝ) :
    u < geometricBound X Y r ↔
      ∃ q : ℚ, u < ((q:ℝ):EReal) ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ a ∈ Ioo (0:ℝ) 1,
          Real.exp (a*(q:ℝ)+(1-a)*r) * (matPosRpow (geometricArc X s) a *
            matPosRpow (geometricArc Y t) (1-a)).trace.re < 1 := by
  constructor
  · intro h
    obtain ⟨d,hd,dk⟩ := EReal.exists_between_coe_real h
    obtain ⟨e,de,ek⟩ := EReal.exists_between_coe_real dk
    obtain ⟨q,dq,qe⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp de)
    exact ⟨q,hd.trans (EReal.coe_lt_coe_iff.mpr dq),
      (geometricBound_cut hx hy _ _).mp ((EReal.coe_lt_coe_iff.mpr qe).trans ek)⟩
  rintro ⟨q,hq,h⟩
  exact hq.trans ((geometricBound_cut hx hy _ _).mpr h)

end QuantumSpectral

#print axioms QuantumSpectral.petzRegion_compact
#print axioms QuantumSpectral.petzPair_lower
#print axioms QuantumSpectral.petzTrial_order
#print axioms QuantumSpectral.petzPair_antitone
#print axioms QuantumSpectral.geometricArc_compact
#print axioms QuantumSpectral.geometricArc_mem
#print axioms QuantumSpectral.geometricBound_best
#print axioms QuantumSpectral.geometricBound_attained
#print axioms QuantumSpectral.geometricBound_pair
#print axioms QuantumSpectral.geometricBound_cut
#print axioms QuantumSpectral.geometricBound_gap
