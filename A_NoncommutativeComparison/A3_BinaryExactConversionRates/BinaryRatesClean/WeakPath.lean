import ArcResult
import QuantumCommon.MeanDualRebase

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {ρ σ : Sq G}

def firstMix (ρ σ : Sq G) (d : ℝ) : Sq G := (1-d) • ρ + d • σ

def PreWeak (ρ σ : Sq G) (P : (Fin 2 → Sq G) → Prop) : Prop :=
  ∀ U ∈ 𝓝 ρ, ∃ A ∈ U, IsQuantumState A ∧ P (binaryRows A σ)

def Corrects (ρ σ : Sq G) : Prop :=
  ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ A in 𝓝 ρ,
    IsQuantumState A → Exact (binaryRows A σ) (binaryRows (firstMix ρ σ d) σ)

omit [DecidableEq G] in
theorem firstMix_state (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    {d : ℝ} (hd : d ∈ Set.Ioo (0:ℝ) 1) : IsQuantumState (firstMix ρ σ d) := by
  refine ⟨(hr.1.smul (sub_nonneg.mpr hd.2.le)).add (hs.1.smul hd.1.le),?_⟩
  rw [firstMix,trace_add,trace_smul,trace_smul,hr.2,hs.2,← add_smul,sub_add_cancel,one_smul]

omit [Fintype G] [DecidableEq G] in
theorem firstMix_limit (ρ σ : Sq G) :
    Tendsto (firstMix ρ σ) (𝓝[>] (0:ℝ)) (𝓝 ρ) := by
  have c : Continuous (firstMix ρ σ) := by unfold firstMix; fun_prop
  simpa [firstMix] using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

theorem preWeak_iff (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (hc : Corrects ρ σ)
    (P : (Fin 2 → Sq G) → Prop) (post : ∀ {A B}, P A → Exact A B → P B) :
    PreWeak ρ σ P ↔ ∀ d ∈ Set.Ioo (0:ℝ) 1, P (binaryRows (firstMix ρ σ d) σ) := by
  constructor
  · intro q d hd
    obtain ⟨A,hA,ha,p⟩ := q _ (hc d hd)
    exact post p (hA ha)
  · intro q U hu
    have e : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Set.Ioo (0:ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨d,hd,hU⟩ := (e.and ((firstMix_limit ρ σ).eventually hu)).exists
    exact ⟨_,hU,firstMix_state hr hs hd,q d hd⟩

theorem weak_floor_iff (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (hc : Corrects ρ σ)
    (X : Fin 2 → Sq I) (r : ℝ) :
    PreWeak ρ σ (fun Y => EventuallyFloor (plainBlocks X Y) r) ↔
    ∀ d ∈ Set.Ioo (0:ℝ) 1, EventuallyFloor (plainBlocks X (binaryRows (firstMix ρ σ d) σ)) r := by
  apply preWeak_iff hr hs hc
  rintro A B ⟨N,h⟩ t
  exact ⟨N,fun n hn => mean_plain_transport (exact_id X) (h n hn) t⟩

theorem weak_overlap_iff (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (hc : Corrects ρ σ)
    (X : Fin 2 → Sq I) (n m : ℕ) :
    PreWeak ρ σ (fun Y => overlapBlocks X Y n m) ↔
    ∀ d ∈ Set.Ioo (0:ℝ) 1, overlapBlocks X (binaryRows (firstMix ρ σ d) σ) n m :=
  preWeak_iff hr hs hc _ (fun p t => mean_overlap_transport (exact_id X) p t)

end ArcRates
#print axioms ArcRates.firstMix
#print axioms ArcRates.PreWeak
#print axioms ArcRates.Corrects
#print axioms ArcRates.firstMix_state
#print axioms ArcRates.firstMix_limit
#print axioms ArcRates.preWeak_iff
#print axioms ArcRates.weak_floor_iff
#print axioms ArcRates.weak_overlap_iff
