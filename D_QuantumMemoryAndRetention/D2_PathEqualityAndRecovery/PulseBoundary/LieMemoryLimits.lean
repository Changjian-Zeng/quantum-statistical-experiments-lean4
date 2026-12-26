import LieMemoryPulses

noncomputable section
namespace LieMemory
open Matrix Module Filter Topology
open scoped Matrix.Norms.Frobenius

variable {d m : ℕ} {W : Submodule ℝ (Space d)}

theorem anchor_count {b : Fin m → Space d} (hb : LinearIndependent ℝ b)
    (hm : ∀ i, b i ∈ W) : m ≤ finrank ℝ W := by
  have h : Submodule.span ℝ (Set.range b) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  have t := Submodule.finrank_mono h
  rw [finrank_span_eq_card hb,Fintype.card_fin] at t
  exact t

structure AnchorLimit (W : Submodule ℝ (Space d)) (V : ℕ → Submodule ℝ (Space d)) : Prop where
  maximal : ∀ n, finrank ℝ (V n) ≤ finrank ℝ W
  anchors : ∃ b : Fin (finrank ℝ W) → Space d, LinearIndependent ℝ b ∧
    (∀ i, b i ∈ W) ∧ ∃ f : ℕ → Fin (finrank ℝ W) → Space d,
      (∀ n i, f n i ∈ V n) ∧ ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (b i))

theorem anchored_rank {V : ℕ → Submodule ℝ (Space d)} (h : AnchorLimit W V) :
    ∀ᶠ n in atTop, finrank ℝ (V n) = finrank ℝ W := by
  obtain ⟨b,hb,_,f,hf,ht⟩ := h.anchors
  have hl : Tendsto f atTop (𝓝 b) := tendsto_pi_nhds.mpr ht
  exact (hl.eventually hb.eventually).mono fun n hi =>
    le_antisymm (h.maximal n) (anchor_count hi (hf n))

theorem anchored_limit {V : ℕ → Submodule ℝ (Space d)} (h : AnchorLimit W V)
    {y : ℕ → Space d} {x : Space d} (hy : ∀ᶠ n in atTop, y n ∈ V n)
    (ht : Tendsto y atTop (𝓝 x)) : x ∈ W := by
  obtain ⟨b,hb,hb',f,hf,hl⟩ := h.anchors
  by_contra hx
  have i : x ∉ Submodule.span ℝ (Set.range b) := by
    have p : Submodule.span ℝ (Set.range b) ≤ W :=
      Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hb' k)
    exact fun hn => hx (p hn)
  let g := fun n => (Fin.cons (y n) (f n) : Fin (finrank ℝ W+1) → Space d)
  have hp : Tendsto g atTop (𝓝 (Fin.cons x b)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    cases j using Fin.cases with
    | zero => simpa [g] using ht
    | succ a => simpa [g] using hl a
  obtain ⟨n,hn,hi⟩ := (hy.and (hp.eventually (hb.finCons i).eventually)).exists
  have hm (j) : g n j ∈ V n := by
    cases j using Fin.cases with
    | zero => simpa [g] using hn
    | succ a => simpa [g] using hf n a
  exact (Nat.not_succ_le_self _) ((anchor_count hi hm).trans (h.maximal n))

variable {F : Type} {V : F → Submodule ℝ (Space d)} {U : F → Space d}
  {S T : Set (Space d)}

def maximalFamily (V : F → Submodule ℝ (Space d)) (f : F) :=
  ∀ g, finrank ℝ (V g) ≤ finrank ℝ (V f)

theorem choose_maximal [Nonempty F] (V : F → Submodule ℝ (Space d)) :
    ∃ f, maximalFamily V f := by
  let a := fun f => finrank ℝ (V f)
  have h : BddAbove (Set.range a) := by
    refine ⟨finrank ℝ (Space d),?_⟩
    rintro _ ⟨f,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨f,hf⟩ := Nat.sSup_mem (Set.range_nonempty a) h
  exact ⟨f,fun g => (le_csSup h (Set.mem_range_self g)).trans_eq hf.symm⟩

def EndLimit (S : Set (Space d)) (V : F → Submodule ℝ (Space d)) (U : F → Space d) :=
  ∀ f, maximalFamily V f → ∀ X ∈ S, ∃ B D : ℕ → Space d,
    Tendsto B atTop (𝓝 (U f)) ∧ Tendsto D atTop (𝓝 X) ∧
    ∀ᶠ n in atTop, (B n)ᴴ * D n * B n ∈ V f

def AddedLimit (T : Set (Space d)) (V : F → Submodule ℝ (Space d)) (U : F → Space d) :=
  ∀ f, maximalFamily V f → ∀ A ∈ T, ∃ g : ℕ → F,
    AnchorLimit (V f) (V ∘ g) ∧ Tendsto (U ∘ g) atTop (𝓝 (A*U f))

theorem limit_words (base : EndLimit S V U) (added : AddedLimit T V U)
    {f : F} (hf : maximalFamily V f) (X : Space d) (hx : X ∈ S) (Q : Space d)
    (hq : Q ∈ Submonoid.closure T) :
    (Q*U f)ᴴ * X * (Q*U f) ∈ V f := by
  induction hq using Submonoid.closure_induction_right generalizing f with
  | one =>
    obtain ⟨B,D,hb,hd,h⟩ := base f hf X hx
    rw [Matrix.one_mul]
    exact (V f).isClosed_of_finiteDimensional.mem_of_tendsto ((hb.star.mul hd).mul hb) h
  | mul_right Q _ A ha ih =>
    obtain ⟨g,hg,hu⟩ := added f hf A ha
    have hm : ∀ᶠ n in atTop, maximalFamily V (g n) := by
      filter_upwards [anchored_rank hg] with n hn a
      exact (hf a).trans_eq hn.symm
    have ht : Tendsto (fun n => Q * U (g n)) atTop (𝓝 (Q * (A*U f))) :=
      tendsto_const_nhds.mul hu
    rw [Matrix.mul_assoc Q]
    exact anchored_limit hg (y := fun n => (Q*U (g n))ᴴ * X * (Q*U (g n)))
      (hm.mono fun _ h => ih h) ((ht.star.mul tendsto_const_nhds).mul ht)

theorem maximal_generation (base : EndLimit S V U) (added : AddedLimit T V U)
    (hs : S ⊆ closure (jumpDirections T))
    {f : F} (hf : maximalFamily V f) (hu : (U f)ᴴ * U f = 1)
    (hn : ∀ X ∈ hull S, U f * X * (U f)ᴴ ∈ hull S)
    (hv : V f ≤ hull S) : V f = hull S :=
  pulse_generation hs (limit_words base added hf) hu hn hv

end LieMemory
