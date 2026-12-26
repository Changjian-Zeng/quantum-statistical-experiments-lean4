import DivergenceBarycenter.Representation
import DivergenceBarycenter.Endpoints
import DivergenceBarycenter.Pointwise

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {X : Type*} {S : System X} {P : Set (X → ℝ)} {D : X → ℝ}
  {s : spectrum S P → EReal} {t : EReal} {F : ℝ → X → X → X}

structure FlagLaw (S : System X) (F : ℝ → X → X → X) (k : X → ℝ) (t : EReal) : Prop where
  single : ∀ x p, p ∈ middle → k (F p x S.unit) = H t p (k x)
  pair : t = ⊤ ∨ t = ⊥ → ∀ x y, k (F (1/2) x y) = extremum t (k x) (k y)

def layer (s : spectrum S P → EReal) := Subtype.val '' {k | s k = 0}

section
variable [MeasurableSpace (spectrum S P)] [BorelSpace (spectrum S P)]
  {μ : Measure (spectrum S P)} [IsProbabilityMeasure μ]

omit [BorelSpace (spectrum S P)] [IsProbabilityMeasure μ] in
theorem flag_mean (h : ∀ x, Mean μ (fun k => k.val x) (D x))
    (u : ∀ k : spectrum S P, FlagLaw S F k.val (s k)) (v : FlagLaw S F D t) (x : X) :
    Matches μ s (fun k => k.val x) t (D x) H := by
  intro p hp
  exact (h (F p x S.unit)).change
    (Eventually.of_forall fun k => (u k).single x p hp) (v.single x p hp)

theorem identify_measure (a : Tests S P) (d : Divergence S D) (du : D S.ref = 1)
    (h : ∀ x, Mean μ (fun k => k.val x) (D x))
    (hs : Continuous s) (u : ∀ k : spectrum S P, FlagLaw S F k.val (s k))
    (v : FlagLaw S F D t) :
    (∀ᵐ k ∂μ, s k = t) ∧ (t = 0 → D ∈ closure (convexHull ℝ (layer s))) ∧
      (t ≠ 0 → D ∈ spectrum S P) := by
  have m : Matches μ s (fun _ => 1) t 1 H := by
    intro p hp
    apply (h (F p S.ref S.unit)).change
    · exact Eventually.of_forall fun k => by rw [(u k).single _ _ hp,(a.laws k).2]
    · rw [v.single _ _ hp,du]
  have e : ∀ᵐ k ∂μ, s k = t := by
    cases t using EReal.rec with
    | bot => exact endpoint_parameter hs.measurable (Or.inr rfl) m
    | top => exact endpoint_parameter hs.measurable (Or.inl rfl) m
    | coe r => exact finite_parameter hs.measurable m
  refine ⟨e,?_,?_⟩
  · intro ht
    apply pointwise_hull _ h
    filter_upwards [e] with k hk
    exact ⟨k,hk.trans ht,rfl⟩
  intro ht
  apply simultaneous (μ := μ) a.compact
  intro x
  by_cases endpt : t = ⊤ ∨ t = ⊥
  · refine endpoint_coordinate (t := t) (d.nonneg x) (h x) ?_
    intro n l
    apply (h (F (1/2) (S.pow x n) (S.pow S.ref l))).change
    · filter_upwards [e] with k hk
      obtain ⟨dk,uk⟩ := a.laws k
      rw [(u k).pair (by rwa [hk]),dk.pow,dk.pow,uk,mul_one,hk]
    · rw [v.pair endpt,d.pow,d.pow,du,mul_one]
  cases t using EReal.rec with
  | bot => exact (endpt (Or.inr rfl)).elim
  | top => exact (endpt (Or.inl rfl)).elim
  | coe r =>
    obtain ⟨n,hn⟩ := S.prepare x
    apply fixed_coordinate (x := fun k : spectrum S P => k.val x)
      (EReal.coe_ne_zero.mp ht) (coord x).continuous.measurable (M := n)
    · intro k
      obtain ⟨dk,uk⟩ := a.laws k
      have b := dk.mono _ _ hn
      rw [dk.pow,uk,mul_one] at b
      exact ⟨dk.nonneg x,b⟩
    intro p hp
    apply (Mean.change (flag_mean h u v x p hp) _ rfl)
    filter_upwards [e] with k hk
    rw [hk]

end

theorem Tests.identify (a : Tests S P) (d : Divergence S D) (pos : 0 < D S.ref)
    (hs : Continuous s) (u : ∀ k : spectrum S P, FlagLaw S F k.val (s k))
    (v : FlagLaw S F (normalize S D) t) :
    Represented S P D ∧
    (t = 0 → normalize S D ∈ closure (convexHull ℝ (layer s))) ∧
    (t ≠ 0 → normalize S D ∈ spectrum S P) := by
  have rep := ((a.represent d).resolve_left (by
    intro e
    rw [e] at pos
    exact lt_irrefl _ pos)).2
  refine ⟨rep,?_⟩
  let _ := borel (spectrum S P)
  let _ : BorelSpace (spectrum S P) := ⟨rfl⟩
  let _ : CompactSpace (spectrum S P) := isCompact_iff_compactSpace.mp a.compact
  obtain ⟨μ,pr,_,m⟩ := rep
  have h (x : X) : Mean μ (fun k => k.val x) (normalize S D x) := by
    refine ⟨(coord x).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),?_⟩
    rw [normalize,eq_div_iff pos.ne',mul_comm,← m]
  exact (identify_measure a (d.normed pos) (div_self pos.ne') h hs u v).2

end DivergenceBarycenter
