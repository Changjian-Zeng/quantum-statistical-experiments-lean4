import SupportFrame
import NearTransfer

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder

variable {I J D E τ : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {X : τ → Sq I} {Y : τ → Sq J} {A : τ → Sq D} {B : τ → Sq E}

/-- The auxiliary can depend on the tolerance. Its common support need not
be the entire ambient space. -/
def NearCommonReturn (X : τ → Sq I) (Y : τ → Sq J)
    (hy : ∀ i, IsQuantumState (Y i)) (o : τ) (ε : ℝ) : Prop :=
  ∃ (H : Type) (_f : Fintype H) (_d : DecidableEq H) (K : τ → Sq H),
    (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    NearProduct X Y K hy o ε

def NearFaithfulReturn (X : τ → Sq I) (Y : τ → Sq J)
    (hy : ∀ i, IsQuantumState (Y i)) (o : τ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (K : τ → Sq (Fin k)), (∀ i, IsFaithfulState (K i)) ∧ NearProduct X Y K hy o ε

theorem row_near_common_iff (xa : Exact X A) (ax : Exact A X)
    (yb : Exact Y B) (by' : Exact B Y)
    (hy : ∀ i, IsQuantumState (Y i)) (hb : ∀ i, IsQuantumState (B i)) (o : τ) (ε : ℝ) :
    NearCommonReturn X Y hy o ε ↔ NearFaithfulReturn A B hb o ε := by
  let : Nonempty τ := ⟨o⟩
  constructor
  · rintro ⟨H,f,d,K,hk,hs,h⟩
    obtain ⟨k,L,hl,kl,lk⟩ := row_support_frame hk hs
    exact ⟨k,L,hl,(row_near_product_iff xa ax yb by' kl lk hy hb o ε).mp h⟩
  · rintro ⟨k,K,hk,h⟩
    refine ⟨Fin k,inferInstance,inferInstance,K,fun i => (hk i).isQuantumState,?_,
      (row_near_product_iff xa ax yb by' (exact_id K) (exact_id K) hy hb o ε).mpr h⟩
    have full (i : τ) : LinearMap.range (K i).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hk i).1.isUnit)
    intro i j
    rw [full i,full j]

/-- One pair of faithful coordinate systems works simultaneously for
all thresholds, anchor labels, tolerances and choices of the auxiliary. -/
theorem row_common_transfer [Nonempty τ]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (sy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) :
    ∃ (d e : ℕ) (U : τ → Sq (Fin d)) (V : τ → Sq (Fin e))
      (_hu : ∀ i, IsFaithfulState (U i)) (hv : ∀ i, IsFaithfulState (V i)),
      Exact X U ∧ Exact U X ∧ Exact Y V ∧ Exact V Y ∧
      plainBlocks X Y = plainBlocks U V ∧
      (∀ o ε, NearPlain X Y hy o ε ↔ NearPlain U V (fun i => (hv i).isQuantumState) o ε) ∧
      (∀ o ε, NearCommonReturn X Y hy o ε ↔
        NearFaithfulReturn U V (fun i => (hv i).isQuantumState) o ε) := by
  obtain ⟨d,U,hu,xu,ux⟩ := row_support_frame hx sx
  obtain ⟨e,V,hv,yv,vy⟩ := row_support_frame hy sy
  exact ⟨d,e,U,V,hu,hv,xu,ux,yv,vy,mean_plain_rebase xu ux yv vy,
    row_near_plain_iff xu ux yv vy hy _,row_near_common_iff xu ux yv vy hy _⟩

end QuantumCommon
