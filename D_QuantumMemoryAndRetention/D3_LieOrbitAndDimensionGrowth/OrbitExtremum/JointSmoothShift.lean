import JointSmooth

noncomputable section
namespace LieMemory
open Matrix Module Filter Metric Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder ContDiff
variable {d h : ℕ} {X : Fin h → Space d} {a : Fin h} {ε : ℝ} {P Q : PulseData X a}

theorem SmoothPulses.add_family (hp : SmoothPulses ε P)
    (hk : P.K ⊆ Q.K) {κ : Type} [Fintype κ]
    (k : κ → Fin h) (c : κ → ℝ → ℝ) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hs : ∀ i, tsupport (c i) ⊆ Q.K) (ho : ∀ i, Disjoint P.K (tsupport (c i)))
    (hd : Pairwise (fun i j => Disjoint (tsupport (c i)) (tsupport (c j))))
    (ha : ∀ i t, c i t ∈ Set.Icc (0:ℝ) 1 ∧ c i t < ε)
    (hz : ∀ t, Q.Z t = P.Z t + ∑ i, c i t • siteVector X a (k i) (fun _ => 1) t) :
    SmoothPulses ε Q := by
  obtain ⟨ι,fi,j,b,hb,s,d,u,z⟩ := hp
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim j k,Sum.elim b c,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hb i
    · exact hc i
  · rintro (i|i)
    · exact (s i).trans hk
    · exact hs i
  · rintro (i|i) (l|l) hil
    · exact d (fun e => hil (congrArg Sum.inl e))
    · exact (ho l).mono_left (s i)
    · exact ((ho i).mono_left (s l)).symm
    · exact hd (fun e => hil (congrArg Sum.inr e))
  · rintro (i|i)
    · exact u i
    · exact ha i
  intro t
  rw [hz,z,Fintype.sum_sum_type]
  rfl

theorem SmoothPulses.translate (hp : SmoothPulses ε P) (c : ℝ) :
    SmoothPulses ε (shiftPulse P c) := by
  obtain ⟨ι,fi,j,b,hb,s,d,u,z⟩ := hp
  let f (x : ℝ) := x - c
  have hf : ContDiff ℝ ∞ f := contDiff_id.sub contDiff_const
  have sub (i) : tsupport (b i ∘ f) ⊆ f ⁻¹' tsupport (b i) :=
    tsupport_comp_subset_preimage (b i) hf.continuous
  refine ⟨ι,fi,j,fun i => b i ∘ f,fun i => (hb i).comp hf,?_,?_,fun i t => u i (f t),?_⟩
  · intro i t ht
    exact ⟨f t,s i (sub i ht),add_sub_cancel _ _⟩
  · intro i k h
    exact (Disjoint.preimage f (d h)).mono (sub i) (sub k)
  intro t
  change (turn (anchor (X a)) c)ᴴ * P.Z (t-c) * turn (anchor (X a)) c = _
  rw [z,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,translated_site,add_sub_cancel]
  rfl

theorem SmoothPulses.append_shift (hp : SmoothPulses ε P) (hq : SmoothPulses ε Q)
    {c : ℝ} (hd : Disjoint P.K (shiftPulse Q c).K) :
    SmoothPulses ε (appendShift P Q c) := by
  obtain ⟨ι,fi,j,b,hb,s,d,u,z⟩ := hq.translate c
  refine hp.add_family ?_ j b hb ?_ (fun i => hd.mono_right (s i)) d u ?_
  · rw [appendShift_K P Q hd]
    exact Set.subset_union_left
  · intro i
    rw [appendShift_K P Q hd]
    exact (s i).trans Set.subset_union_right
  · intro t
    rw [appendShift_Z P Q hd,Pi.add_apply,z]

theorem SmoothPulses.add_box (hp : SmoothPulses ε P)
    {p : ℕ} (j : Fin p → Fin h) {y : Fin p → ℝ} (D : ∀ i, ContDiffBump (y i))
    (out : ∀ i, tsupport (D i) ⊆ P.Kᶜ)
    (dj : Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))))
    {t : ℝ} (ht : t < min ε 1) {v : Coordinates p} (hv : v ∈ amplitudeBox p t)
    (hz : Q.Z = pulseLog X a P.Z j D (1,v)) (hk : Q.K = P.K ∪ ⋃ i, tsupport (D i)) :
    SmoothPulses ε Q := by
  let b (i : Fin p) (u : ℝ) := v i * D i u
  have sub (i : Fin p) : tsupport (b i) ⊆ tsupport (D i) :=
    tsupport_mul_subset_right (f := fun _ => v i) (g := D i)
  refine hp.add_family ?_ j b (fun i => contDiff_const.mul (D i).contDiff) ?_ ?_ ?_ ?_ ?_
  · rw [hk]
    exact Set.subset_union_left
  · intro i
    rw [hk]
    exact (sub i).trans ((Set.subset_iUnion (fun k => tsupport (D k)) i).trans
      Set.subset_union_right)
  · intro i
    exact Set.disjoint_left.mpr fun _ h h' => out i (sub i h') h
  · intro i k h
    exact (dj h).mono (sub i) (sub k)
  · intro i u
    have l : b i u < min ε 1 := (mul_le_of_le_one_right (hv i).1.le (D i).le_one).trans_lt
      ((hv i).2.trans ht)
    obtain ⟨l₁,l₂⟩ := lt_min_iff.mp l
    exact ⟨⟨mul_nonneg (hv i).1.le (D i).nonneg,l₂.le⟩,l₁⟩
  · intro u
    rw [hz,pulseLog_apply,one_smul]

end LieMemory
