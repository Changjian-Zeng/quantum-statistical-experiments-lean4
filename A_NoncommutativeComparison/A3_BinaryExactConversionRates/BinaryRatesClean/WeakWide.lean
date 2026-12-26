import WeakExpansion

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {ρ σ : Sq G}

def WideWeak (ρ σ : Sq G)
    (P : ∀ (D : Type) [Fintype D] [DecidableEq D], (Fin 2 → Sq D) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (V : Matrix J G ℂ) (A : Sq J),
      Vᴴ * V = 1 ∧ IsQuantumState A ∧ traceNear A (V*ρ*Vᴴ) ε ∧
      P J (binaryRows A (V*σ*Vᴴ))

theorem wide_iff_mixed (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (P : ∀ (D : Type) [Fintype D] [DecidableEq D], (Fin 2 → Sq D) → Prop)
    (post : ∀ (D : Type) [Fintype D] [DecidableEq D] {X : Fin 2 → Sq D} {Y : Fin 2 → Sq G},
      P D X → Exact X Y → P G Y) :
    WideWeak ρ σ P ↔ ∀ d ∈ Set.Ioo (0:ℝ) 1, P G (binaryRows (firstMix ρ σ d) σ) := by
  constructor
  · intro p d hd
    obtain ⟨ε,hε,h⟩ := corrects_lift hr hs hd
    obtain ⟨J,f,k,V,A,v,a,e,q⟩ := p ε hε
    exact post J q (h J V v A a e)
  · intro p ε hε
    obtain ⟨d,hd,u⟩ := exists_between (lt_min zero_lt_one (half_pos hε))
    have l : d ∈ Set.Ioo (0:ℝ) 1 := ⟨hd,u.trans_le (min_le_left _ _)⟩
    have w := u.trans_le (min_le_right _ _)
    refine ⟨G,inferInstance,inferInstance,1,firstMix ρ σ d,by simp,firstMix_state hr hs l,?_,?_⟩
    · rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
      exact traceNear_mix hr hs hd.le (by linarith)
    · rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
      exact p d l

theorem wide_iff_pre (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (P : ∀ (D : Type) [Fintype D] [DecidableEq D], (Fin 2 → Sq D) → Prop)
    (post : ∀ (D : Type) [Fintype D] [DecidableEq D] {X : Fin 2 → Sq D} {Y : Fin 2 → Sq G},
      P D X → Exact X Y → P G Y) :
    WideWeak ρ σ P ↔ PreWeak ρ σ (P G) :=
  (wide_iff_mixed hr hs P post).trans
    (preWeak_iff hr hs (corrects_all hr hs) (P G) (post G)).symm

theorem wide_floor_iff (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (X : Fin 2 → Sq I) (r : ℝ) :
    WideWeak ρ σ (fun D [Fintype D] [DecidableEq D] Y => EventuallyFloor (plainBlocks X Y) r) ↔
      PreWeak ρ σ (fun Y => EventuallyFloor (plainBlocks X Y) r) := by
  apply wide_iff_pre hr hs
  rintro D _ _ A B ⟨N,h⟩ t
  exact ⟨N,fun n hn => mean_plain_transport (exact_id X) (h n hn) t⟩

theorem wide_overlap_iff (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (X : Fin 2 → Sq I) (n m : ℕ) :
    WideWeak ρ σ (fun D [Fintype D] [DecidableEq D] Y => overlapBlocks X Y n m) ↔
      PreWeak ρ σ (fun Y => overlapBlocks X Y n m) := by
  apply wide_iff_pre hr hs
  intro D _ _ A B p t
  exact mean_overlap_transport (exact_id X) p t

end ArcRates
#print axioms ArcRates.WideWeak
#print axioms ArcRates.wide_iff_mixed
#print axioms ArcRates.wide_iff_pre
#print axioms ArcRates.wide_floor_iff
#print axioms ArcRates.wide_overlap_iff
