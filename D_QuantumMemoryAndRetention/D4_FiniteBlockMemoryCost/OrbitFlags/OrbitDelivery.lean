import OrbitBranches
import QuantumCommon.PairedTower
import QuantumCommon.Discard

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {d n m : ℕ} {X : Fin 2 → Space d}

theorem layer_right (A : Matrix (Fin d) (Fin 2) ℂ) (Q : Space 2) (m : ℕ) :
    layerPower A m * tensorPowerMat Q m = layerPower (A * Q) m := by
  ext u v
  simp only [Matrix.mul_apply,tensorPowerMat_apply,layerPower,of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j l => A (u j) l * Q l (v j))).symm

/-- Discard copies before the memory restriction. Trace-one is sufficient. -/
theorem discard (hx : ∀ i, (X i).trace = 1) (le : m ≤ n) :
    Exact (copies X n) (copies X m) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨Φ,hΦ⟩ := exact_drop (fun i => tensorPowerMat (X i) m)
    (fun i => tensorPowerMat (X i) l) (fun i => by rw [tensorPowerMat_trace,hx i,one_pow])
  refine ⟨relabel (splitWord (Fin d) m l) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only [copies] at hΦ ⊢
  rw [tensor_split,relabel_apply,hΦ i]
  rfl

/-- Whenever the two rows have disjoint private sectors outside a common
qubit, the output block can be carried in dimension at most m+1. -/
theorem deliver {Q : Fin 2 → Space 2} (hx : ∀ i, IsQuantumState (X i))
    (hq : ∀ i, (Q i).IsHermitian) (V : Matrix (Fin d) (Fin 2) ℂ) (hv : Vᴴ * V = 1)
    (he : ∀ i, X i * V = V * Q i) (ho : V * Vᴴ * (X 0 * X 1) = X 0 * X 1)
    (le : m ≤ n) : RankExact (m+1) (copies X n) (copies X m) := by
  have iso : (layerPower V m)ᴴ * layerPower V m = 1 := by
    rw [layerPower_gram,hv,tensorPowerMat_one]
  have intertwine (i) : copies X m i * layerPower V m = layerPower V m * copies Q m i := by
    rw [copies,copies,layerPower_mul,he,layer_right]
  have capture : layerPower V m * (layerPower V m)ᴴ * (copies X m 0 * copies X m 1) =
      copies X m 0 * copies X m 1 := by
    rw [copies,copies,layerPower_range,tensorPowerMat_mul,tensorPowerMat_mul,ho]
  obtain ⟨τ,ht,K,hn,hr,hc⟩ := qubit_detecting_family m
  obtain ⟨Ψ,hk,fix⟩ := detection
    (fun i => tensorPowerMat_isHermitian (hx i).1.isHermitian m)
    (fun i => tensorPowerMat_isHermitian (hq i) m)
    (layerPower V m) iso intertwine capture K hn (Nat.succ_pos m) hr (fun t i => hc t (Q i))
  obtain ⟨Φ,hΦ⟩ := discard (fun i => (hx i).2) le
  refine ⟨Ψ.comp Φ,fun j => ?_,fun i => ?_⟩
  · exact (rank_mul_le_left _ _).trans (hk (finProdFinEquiv.symm j).1)
  · rw [CPTPMap.comp_apply,hΦ]
    exact fix i

end OrbitFlags

#print axioms OrbitFlags.layer_right
#print axioms OrbitFlags.discard
#print axioms OrbitFlags.deliver
