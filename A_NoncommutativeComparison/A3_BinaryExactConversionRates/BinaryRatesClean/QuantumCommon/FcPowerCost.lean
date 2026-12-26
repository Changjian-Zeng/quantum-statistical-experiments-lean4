import QuantumCommon.FcPow
import QuantumCommon.FcTransport

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

abbrev fcBlock (X : Fin 2 → Sq I) (n : ℕ) : Fin 2 → Sq (Fin n → I) :=
  fun i => tensorPowerMat (X i) n

def fcBlockCost (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (J : Finset (Fin 2)) (n : ℕ) :=
  fcCost (fcBlock X n) (fcBlock Y n) J

theorem fcBlock_state (hx : ∀ i, IsQuantumState (X i)) (n : ℕ) (i : Fin 2) :
    IsQuantumState (fcBlock X n i) := tensorPowerMat_isQuantumState (hx i) n

theorem fcMass_pow (J : Finset (Fin 2)) (s : ℝ) (n : ℕ) :
    (fun i => fcMass J s i ^ n) = fcMass J (n*s) := by
  ext i
  by_cases hi : i ∈ J <;> simp [fcMass,hi,← exp_nat_mul]

theorem fcRows_power_at (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    FcAt (fcBlock (fcRows X (fcMass J s)) n) Y J t ↔
      FcAt (fcBlock X n) Y J (t+n*s) := by
  have hn : 0 ≤ (n:ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs
  obtain ⟨a,b⟩ := fcRows_power_exact hx (fun i => (fcMass_pos J s i).le) (fcMass_le J hs) n
  rw [fcMass_pow] at a b
  have he := fcAt_invariant (J := J) (t := t) a b (exact_id Y) (exact_id Y)
  rw [he]
  unfold FcAt
  rw [and_iff_right ht,and_iff_right (add_nonneg ht hn),fcMass_add,
    fcRows_fits_iff (fcBlock_state hx n) hy (fun i => (fcMass_pos J _ i).le)
      (fcMass_le J hn) (fun i => (fcMass_pos J _ i).le) (fcMass_le J ht)]

theorem fcRows_power_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : 0 ≤ s) (n : ℕ) :
    Exact (fcBlock (fcRows X (fcMass J s)) n) Y ↔ FcAt (fcBlock X n) Y J (n*s) := by
  rw [← fcZero (J := J) (fcBlock_state (fcRows_state hx
    (fun i => (fcMass_pos J s i).le) (fcMass_le J hs)) n) hy,
    fcRows_power_at hx hy hs le_rfl,zero_add]

theorem fcRows_power_finite (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : 0 ≤ s) (n : ℕ) :
    (∃ t, FcAt (fcBlock (fcRows X (fcMass J s)) n) Y J t) ↔
      ∃ t, FcAt (fcBlock X n) Y J t := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,(fcRows_power_at hx hy hs ht.1 n).mp ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,(fcRows_power_at hx hy hs ht.1 n).mpr
      (fcAt_mono (fcBlock_state hx n) ht (le_add_of_nonneg_right (by positivity)))⟩

theorem fcRows_power_cost (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : 0 ≤ s) (n : ℕ) (h : ∃ t, FcAt (fcBlock X n) Y J t) :
    fcCost (fcBlock (fcRows X (fcMass J s)) n) Y J =
      max 0 (fcCost (fcBlock X n) Y J - n*s) := by
  have h' := (fcRows_power_finite hx hy hs n).mpr h
  have hm := (fcLeast h').1
  refine le_antisymm ((fcLeast h').2 ?_) (max_le hm.1 ?_)
  · apply (fcRows_power_at hx hy hs (le_max_left _ _) n).mpr
    exact (fcCost_iff (fcBlock_state hx n) h _).mpr
      (sub_le_iff_le_add.mp (le_max_right _ _))
  · exact sub_le_iff_le_add.mpr ((fcLeast h).2 ((fcRows_power_at hx hy hs hm.1 n).mp hm))

end QuantumCommon
