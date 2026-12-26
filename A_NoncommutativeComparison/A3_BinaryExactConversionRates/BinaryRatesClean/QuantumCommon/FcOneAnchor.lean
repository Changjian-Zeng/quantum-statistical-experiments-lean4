import QuantumCommon.FcOneSample
import QuantumCommon.FcPowFinite

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

/-- Choose a positive rate below a guaranteed detection rate, including perfect detection. -/
theorem fcSample_rate {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    ∃ a : ℝ, 0 < a ∧ q ≤ exp (-a) := by
  have hp : 0 < (1+q)/2 := by linarith
  refine ⟨-log ((1+q)/2),neg_pos.mpr (log_neg hp (by linarith)), ?_⟩
  rw [neg_neg, exp_log hp]
  linarith

theorem fcSample_unit (_i : Fin 2) : IsQuantumState (1 : Sq Unit) := by
  exact ⟨PosSemidef.one,by simp⟩

/-- Constants depend on the source alone. No target support hypothesis is needed. -/
theorem fcSample_one_bounds (hx : ∀ i, IsQuantumState (X i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ binFailure X ≤ exp (-a) ∧
      FcAt (fun _ => (1 : Sq Unit)) X {1} b := by
  obtain ⟨a,ha,ha'⟩ := fcSample_rate (binMiss_data (Z := X 1) (hx 0)).2.2.2.1
    (binMiss_lt (hx 0) hs.not_ge)
  obtain ⟨t,ht⟩ := fcAt_one_of_range (X := fun _ => (1 : Sq Unit)) fcSample_unit hx hs.le
  exact ⟨a,t+1,ha,by linarith [ht.1],ha',fcAt_mono fcSample_unit ht (by linarith)⟩

/-- A uniform comparison for every block length and every target dimension. -/
def FcSampleBounds (X : Fin 2 → Sq I) (J : Finset (Fin 2)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ {G : Type} [Fintype G] [DecidableEq G] (Y : Fin 2 → Sq G),
    (∀ i, IsQuantumState (Y i)) → ∀ n m : ℕ,
    (∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t) ↔
    ∃ k : ℕ, IsLeast {l : ℕ | plainBlocks X Y (n+l) m} k ∧
      fcCost (fcBlock X n) (fcBlock Y m) J / b ≤ k ∧
      k ≤ ⌈fcCost (fcBlock X n) (fcBlock Y m) J / a⌉₊

/-- For strict support inclusion, finite cost is equivalent to attainability
with finitely many extra inputs. -/
theorem fcSample_one (hx : ∀ i, IsQuantumState (X i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin) :
    FcSampleBounds X {1} := by
  obtain ⟨a,b,ha,hb,hm,hc⟩ := fcSample_one_bounds hx hs
  refine ⟨a,b,ha,hb,?_⟩
  intro G _ _ Y hy n m
  constructor
  · exact fcSample_minimum hx ha hb hc (fcSample_anchor hx hy hm)
  · rintro ⟨k,hk,_,_⟩
    exact ⟨_,fcSample_converse hx hc (j := k) hk.1⟩

end QuantumCommon
