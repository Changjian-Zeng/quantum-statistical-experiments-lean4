import NcPathWeights

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
variable {T : Type} [Preorder T] {n k : ℕ} {a ε s : ℝ}
    {γ : T → ℝ} {b t z : T}

theorem PathWeights.step (v : PathWeights D m l g h γ z E)
    {ι κ : Type} [Fintype ι] [Fintype κ] {r : T} (hr : r < z)
    (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (hw : KrausDegree g W.toCPMap) (q : ι → ℝ) (p : ι → κ → ℝ)
    (F : ι → κ → Super m D Unit Unit) (hq : ∑ i, |q i| ≤ 3) (hp : ∀ i, ∑ j, |p i j| ≤ 1)
    (hk : k ≤ 4*h+2) (hB : 1 ≤ B)
    (hf : ∀ i j, p i j ≠ 0 → Nu (PathWeight D (γ z) (k+4)) (F i j) ≤ B) :
    Nu (PathWeight D (γ z) k) (PathPacket f W (γ r) q p F) ≤ 6 * E^2 * B := by
  refine path_packet_cost f W hw (v.pos r) (v.half r) q p F hq hp
    (v.weight k) hB (zero_le_one.trans v.growth) ?_ ?_ ?_
  · rw [path_weight_succ]
    exact v.cap _ (by omega)
  · have he := v.terminal r hr (k+1) (by omega)
    rw [← path_weight_succ] at he
    exact he
  · intro i j hij
    rw [path_weight_succ,path_weight_succ]
    exact v.down f _ (by omega) (hf i j hij)

theorem path_induction [Nonempty D] [Fintype T] (v : PathWeights D m l g h γ z E)
    {A : Super m D Unit Unit} (p : PathForm D m l g γ t A) (ht : t ≤ z)
    (hk : k + 4 * PathRank t ≤ 4*h+2) :
    Nu (PathWeight D (γ z) k) A ≤ PathLimit E (PathRank t) := by
  induction p generalizing k with
  | plain t A hd =>
    have hh := (v.cap k (by omega)).plain A hd
    have hu : PathLimit E 0 = E := by simp
    exact hh.trans (hu.ge.trans (path_limit_mono v.growth (Nat.zero_le _)))
  | @branch U' Q' ι κ _ _ _ _ _ _ r t hrt f W hw q p F hq hp sub ih =>
    have hr := path_rank_lt hrt
    have hb (i j) (hij : p i j ≠ 0) :=
      ih i j hij (k := k+4) (hrt.le.trans ht) (by omega)
    refine (v.step (hrt.trans_le ht) f W hw q p F hq hp (by omega)
      (path_limit_one v.growth (PathRank r)) hb).trans ?_
    rw [path_limit_succ]
    exact path_limit_mono v.growth hr

end NoncommutingTargetRates
