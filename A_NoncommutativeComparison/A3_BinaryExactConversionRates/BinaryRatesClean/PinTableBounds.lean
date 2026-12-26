import ProperTables

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms CircleRead PeakForms
open ArcOrder JointGrid SingleSign CongruentForms TargetForms DiskForms
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) {R : ℝ}
include hz hy

theorem table_initial : (0 : ℝ) ∈ blockSlopes (plainBlocks Z Y) := by
  have st := plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)
  exact ⟨1, 0, by decide, st.empty 1, by simp⟩

theorem table_upper (hZ : HasAnchor Z) (hY : HasAnchor Y)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (upperValues u v hz hy))
    {L : Type} [Fintype L] (s : L → ℝ) (d : ∀ l, 0 < s l) (f : ∀ l, s l < 1)
    (j k : PhaseLabel (Option (Option L))) (q : 0 < tableOrder (anchorWeight s) j k) :
    R * Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput v hy s)) ≤
    Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput u hz s)) := by
  rcases lt_or_ge 0 (Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput v hy s))) with g | g
  · exact (le_div_iff₀ g).mp (p ⟨L, inferInstance, s, j, k, d, f, q, g, rfl⟩)
  · have t := anchor_actual hz hy u v hZ hY (table_initial hz hy) s d f j k q
    rw [zero_mul] at t
    exact (mul_nonpos_of_nonneg_of_nonpos hr g).trans t

theorem table_signed (hZ : HasAnchor Z) (hY : HasAnchor Y)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (fixedValues u v hz hy))
    {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] (a : L → Fin 2) (s : L → ℝ)
    (h0 : ∀ i, a i = 0 → s i = 1) (h1 : ∀ i, a i = 1 → s i < 1)
    (ho : ∀ i, -1 < s i ∧ s i ≠ 0) :
    SignedRows realFamily s R (sample u hz a s) (sample v hy a s) := by
  have nu : Nonempty u.F := anchor_nonempty hz u hZ
  have nv : Nonempty v.F := anchor_nonempty hy v hY
  have h : ∀ i, s i ≤ 1 := by
    intro i
    rcases (show a i = 0 ∨ a i = 1 by omega) with e|e
    · exact (h0 i e).le
    · exact (h1 i e).le
  have g := table_initial hz hy
  constructor
  · intro d i m
    change PhaseLabel (Pairs L) at i
    change ∀ l, 0 < pairMass (freq i) l at m
    have q : 0 < tableOrder s (leftLabel i) (rightLabel i) := by
      apply inv_pos.mpr
      refine Finset.sum_pos (fun l _ => mul_pos (d l) ?_) Finset.univ_nonempty
      rw [marginal, ← marginal_sum]
      exact m l
    apply (direct_slope i s R _ _).mp
    exact trace_ratio_bound hr (pair_actual hz hy u v g a s _ _ d h q)
      (fun _ e => p ⟨nu,L,inferInstance,inferInstance,a,s,h0,h1,Or.inl ⟨d,h,_,_,q,e⟩⟩)
  · intro b t d i _
    change PhaseLabel L at i
    have e := trace_ratio_bound hr (single_actual hz hy u v g a s b i t (ho b).1 d
        (fun l _ => h l))
      (fun _ e => p ⟨nu,L,inferInstance,inferInstance,a,s,h0,h1,
        Or.inr ⟨b,t,(ho b).1,d,fun l _ => h l,i,e⟩⟩)
    change AtSlope R (partner i) (singleOrder b s (freq i)) _ _
    unfold AtSlope traceValue
    rw [single_direct,single_direct]
    exact e

theorem table_lower (hZ : HasAnchor Z) (hY : HasAnchor Y) (U : Charts Z) (V : Charts Y)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (fixedValues U V hz hy))
    {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] (a : L → Fin 2) (s : L → ℝ)
    (h0 : ∀ i, a i = 0 → s i = 1) (h1 : ∀ i, a i = 1 → s i < 1)
    (ho : ∀ i, -1 < s i ∧ s i ≠ 0) :
    SignedRows realFamily s R (sample U hz a s) (sample V hy a s) :=
  table_signed hz hy U V hZ hY hr p a s h0 h1 ho

end PinnedRates
#print axioms PinnedRates.table_initial
#print axioms PinnedRates.table_upper
#print axioms PinnedRates.table_signed
#print axioms PinnedRates.table_lower
