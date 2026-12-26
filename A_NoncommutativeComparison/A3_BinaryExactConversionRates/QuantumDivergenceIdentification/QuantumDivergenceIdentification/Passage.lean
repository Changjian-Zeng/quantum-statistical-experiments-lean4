import QuantumDivergenceIdentification.Continuity

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Topology
variable {X : Type*} {S : System X} {P : Set (X → ℝ)} {F : ℝ → X → X → X}

def binaryLaw (F : ℝ → X → X → X) (k : X → ℝ) (s : EReal) : Prop :=
  ∀ x y p, p ∈ Ioo (0:ℝ) 1 → k (F p x y) = k y + H s p (k x - k y)

theorem graph_closed (F : ℝ → X → X → X) :
    IsClosed {k : X → ℝ | ∃ s, binaryLaw F k s} := by
  let G := {a : (X → ℝ) × EReal | binaryLaw F a.1 a.2}
  have hc : IsClosed G := by
    simp only [G,binaryLaw,Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun p => isClosed_iInter fun hp => ?_
    have b : Continuous (fun a : (X → ℝ) × EReal => (a.1 x - a.1 y, a.2)) := by fun_prop
    have c : Continuous (fun a : (X → ℝ) × EReal => H a.2 p (a.1 x - a.1 y)) :=
      (H_joint hp).comp b
    exact isClosed_eq ((continuous_apply _).comp continuous_fst)
      (((continuous_apply y).comp continuous_fst).add c)
  have eq : {k : X → ℝ | ∃ s, binaryLaw F k s} = Prod.fst '' G := by
    ext k
    constructor
    · rintro ⟨s,h⟩
      exact ⟨(k,s),h,rfl⟩
    · rintro ⟨⟨k,s⟩,h,rfl⟩
      exact ⟨s,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem full_passage (a : Tests S P) (raw : ∀ f ∈ P, ∃ t, binaryLaw F (normalize S f) t) :
    ∃ s : spectrum S P → EReal, Continuous s ∧
      (∀ k : spectrum S P, binaryLaw F k.val (s k)) ∧
      ∀ k : spectrum S P, FlagLaw S F k.val (s k) ∧
        ∀ t, FlagLaw S F k.val t → t = s k := by
  have h : ∀ k : spectrum S P, ∃ t, binaryLaw F k.val t := by
    intro k
    exact closure_minimal (s := normalize S '' P)
      (by rintro _ ⟨f,hf,rfl⟩; exact raw f hf) (graph_closed F) k.property
  choose s hs using h
  have law (k : spectrum S P) : FlagLaw S F k.val (s k) := by
    constructor
    · intro x p hp
      simpa [(a.laws k).1.unit] using hs k x S.unit p (middle_probability hp)
    · intro e x y
      rw [hs k x y _ (middle_probability half_mem)]
      rcases e with e|e <;> simp [e,extremum,H] <;> grind
  have eq (k : spectrum S P) (t) (g : FlagLaw S F k.val t) (p : middle) :
      curve t p = k.val (F p S.ref S.unit) := by
    rw [g.single _ _ p.property,(a.laws k).2]
    rfl
  refine ⟨s,?_,hs,fun k => ⟨law k,fun t ht => curve_injective (funext fun p =>
    (eq k t ht p).trans (eq k _ (law k) p).symm)⟩⟩
  apply curve_embedding.isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro p
  exact (coord (F p S.ref S.unit)).continuous.congr fun k => (eq k _ (law k) p).symm

theorem passage (a : Tests S P) (raw : ∀ f ∈ P, ∃ t, binaryLaw F (normalize S f) t) :
    ∃ s : spectrum S P → EReal, Continuous s ∧
      ∀ k : spectrum S P, FlagLaw S F k.val (s k) ∧
        ∀ t, FlagLaw S F k.val t → t = s k := by
  obtain ⟨s,c,_,h⟩ := full_passage a raw
  exact ⟨s,c,h⟩

theorem from_binary (a : Tests S P)
    (raw : ∀ f ∈ P, ∃ t, binaryLaw F (normalize S f) t)
    {D : X → ℝ} (d : Divergence S D) (pos : 0 < D S.ref)
    {t : EReal} (v : FlagLaw S F (normalize S D) t) (ht : t ≠ 0) :
    normalize S D ∈ spectrum S P := by
  obtain ⟨s,h,u⟩ := passage a raw
  exact (a.identify d pos h (fun k => (u k).1) v).2.2 ht

end QuantumDivergenceIdentification
