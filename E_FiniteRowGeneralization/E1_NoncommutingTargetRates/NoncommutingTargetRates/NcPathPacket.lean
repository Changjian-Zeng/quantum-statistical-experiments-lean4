import NcPathSlots

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}

scoped notation "PathPacket" => (fun {m l : ℕ} {D U Q ι κ : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype ι] [Fintype κ]
    (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (F : ι → κ → Super m D Unit Unit) =>
  PathUp f W (FloorMix Q (PathFrame.u f) γ q p (fun i j => PathDown l f (F i j))))

theorem path_scale {r w : ℝ} (hr : r*w ≤ E) (hu : w ≤ E)
    (hE : 0 ≤ E) (hB : 1 ≤ B) :
    3 * (r * E + B * E) * w ≤ 6 * E^2 * B := by
  have he := le_mul_of_one_le_right (sq_nonneg E) hB
  have hb := zero_le_one.trans hB
  linarith only [he,mul_le_mul_of_nonneg_left hr hE,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hb hE)]

theorem path_packet_cost {ι κ : Type} [Fintype ι] [Fintype κ] (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (hw : KrausDegree g W.toCPMap) {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1/2)
    (q : ι → ℝ) (p : ι → κ → ℝ) (F : ι → κ → Super m D Unit Unit)
    (hq : ∑ i, |q i| ≤ 3) (hp : ∀ i, ∑ j, |p i j| ≤ 1)
    (hM : 1 ≤ M) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (cap : PathCap D m l g (DimCd (Fintype.card D)*M) E)
    (ht : (1 + DimCd (Fintype.card D)*(DimCd (Fintype.card D)*M)*γ)^m ≤ E)
    (hf : ∀ i j, p i j ≠ 0 →
      Nu (DimCd (Fintype.card D)*(DimCd (Fintype.card D)*M))
        (PathDown l f (F i j)) ≤ B * E) :
    Nu M (PathPacket f W γ q p F) ≤ 6 * E^2 * B := by
  let X := FloorMix Q f.u γ q p (fun i j => PathDown l f (F i j))
  refine (path_up_cost f W X hM).trans ?_
  have he := nu_floor_trace m U Q (Register m l Q) cap.one hg.le (by linarith only [hg'])
  rw [f.card] at he
  have h₀ := he.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hf' (i j) (hij : p i j ≠ 0) :
      Nu (DimCd (Fintype.card (U ⊕ Q))*(DimCd (Fintype.card D)*M))
        (PathDown l f (F i j)) ≤ B * E := by
    rw [f.card]
    exact hf i j hij
  have hm := nu_floor_mix Q f.u γ q p _ cap.one (mul_nonneg (zero_le_one.trans hB) hE)
    hq hp h₀ hf'
  have hu := nu_nonneg cap.one (PathEncoder W)
  exact (mul_le_mul_of_nonneg_right hm hu).trans
    (path_scale (cap.encoder f W hw) (cap.encoder_le f W hw) hE hB)

end NoncommutingTargetRates
