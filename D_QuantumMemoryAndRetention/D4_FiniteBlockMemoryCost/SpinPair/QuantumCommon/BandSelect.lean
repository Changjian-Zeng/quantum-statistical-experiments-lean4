import QuantumCommon.SpinRemainder
import QuantumCommon.WaveObserve

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {I F G J S : Type} [Fintype I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype J] [Fintype S]

omit [DecidableEq F] [DecidableEq G] in
theorem band_select (K : J → Matrix F G ℂ) (V : S → Matrix F F ℂ)
    (label : J → S) (g : S → ℝ) (x : I → G → ℂ) (P : Matrix F F ℂ)
    (hl : ∀ j, V (label j) * K j = K j) (hg : ∀ s, 0 ≤ g s) :
    ∑ i : I × J, g (label i.2) * waveNorm (P *ᵥ (K i.2 *ᵥ x i.1))^2 ≤
      ∑ r : I × J × S, g r.2.2 * waveNorm
        (P *ᵥ (V r.2.2 *ᵥ (K r.2.1 *ᵥ x r.1)))^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  have hh : V (label j) *ᵥ (K j *ᵥ x i) = K j *ᵥ x i := by
    rw [Matrix.mulVec_mulVec,hl]
  apply le_trans _ (Finset.single_le_sum
    (f := fun s => g s * waveNorm (P *ᵥ (V s *ᵥ (K j *ᵥ x i)))^2)
    (fun s _ => mul_nonneg (hg s) (sq_nonneg _)) (Finset.mem_univ (label j)))
  rw [hh]

theorem band_observe (K : J → Matrix F G ℂ) (V : S → Matrix F F ℂ)
    (label : J → S) (g : S → ℝ) (x : I → G → ℂ) (P : Matrix F F ℂ)
    {X : Matrix G G ℂ} {Z : Matrix F F ℂ} {a ε : ℝ}
    (hl : ∀ j, V (label j) * K j = K j) (hv : ∑ s, (V s)ᴴ * V s = 1)
    (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    (hp : P.IsHermitian) (hi : P * P = P) (ha : 0 ≤ a)
    (hx : waveFrame x ≤ (a:ℂ) • X) (he : spinNear (waveChannel K X) Z ε) :
    ∑ i : I × J, g (label i.2) * waveNorm (P *ᵥ (K i.2 *ᵥ x i.1))^2 ≤
      a * ((∑ s, g s * (P * (V s * Z * (V s)ᴴ)).trace.re) + ε) := by
  obtain ⟨ht,hd,he⟩ := he
  exact (band_select K V label g x P hl (fun s => (hg s).1)).trans
    (wave_observe K V g hv hg x (fun _ => P) X Z (fun _ => hp)
      (fun _ => hi) ha hx (wave_error_half hd ht he))

theorem band_spread_label {n m r : ℕ} (L : SpinPieces n m r)
    (i : SpinIndex n m r) :
    spinSeat m i.2.1 * (spinSeat m i.2.1)ᴴ * spinSpread L i = spinSpread L i := by
  unfold spinSpread
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (spinSeat m i.2.1)ᴴ (spinSeat m i.2.1),
    spin_seat_unit, Matrix.mul_one]

end QuantumCommon
