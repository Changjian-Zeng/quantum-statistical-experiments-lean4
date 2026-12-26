import QuantumCommon.WinPolyAccess
import QuantumCommon.WinPolyWidth
import QuantumCommon.WinPolyCard
import QuantumCommon.WinMomentMeets

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- The grid for a size cutoff is chosen before both block lengths, the frames,
    the scale and the channel. -/
theorem winPoly_uniform (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ} (hr : 1 < r) :
    ∃ M : ℕ, ∀ l : ℕ, ∃ N : ℕ, (winNetNat N).card ≤ M*(l+1)^2 ∧
      ∀ n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m))
        (c : ℝ), 1 ≤ c → c ≤ 2^l →
      ∀ Ψ : CPTPMap u.W v.W, Ψ.apply u.core = v.core →
      (∀ q ∈ winNetNat N, WinReads u v Ψ c (q:ℝ)) → WinMeets u v Ψ (c*r*r) := by
  obtain ⟨A,B,hw⟩ := winPoly_width hx hy
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let L : ℝ := ((A+B+1:ℕ):ℝ) * Real.log 2
  obtain ⟨M,hM⟩ := winPolyCard_affine (show 0 ≤ L by unfold L; positivity)
    (le_refl (0:ℝ)) hr
  refine ⟨M,fun l => ?_⟩
  obtain ⟨N,hN,h⟩ := hM l
  refine ⟨N,hN,fun n m hn hm u v c hc hc' => ?_⟩
  let W : ℝ := ((max (A*n) (B*m) + l:ℕ):ℝ) * Real.log 2
  have h₁ : max (A*n) (B*m) + l ≤ (A+B+1)*l := by
    have hA := Nat.mul_le_mul_left A hn
    have := Nat.mul_le_mul_left B hm
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega
  have h₂ : W ≤ L * l + 0 := by
    have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₁) hlog.le
    rw [Nat.cast_mul] at e
    unfold W L
    linarith
  exact winPoly_meets (tensorPowerMat_isQuantumState (hx 0) n).1
    (tensorPowerMat_isQuantumState (hy 0) m).1 u v hc hr
    (show WinFits u v c W from hw n m u v c l hc hc') (h W (by unfold W; positivity) h₂)

theorem winPoly_delivery (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) :
    ∃ A B M : ℕ, ∀ l : ℕ, ∃ N : ℕ, (winNetNat N).card ≤ M*(l+1)^2 ∧
      ∀ n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m))
        (c : ℝ), 1 ≤ c → c ≤ 2^l →
      ∀ Ψ : CPTPMap u.W v.W, Ψ.apply u.core = v.core →
      (∀ q ∈ winNetNat N, WinReads u v Ψ c (q:ℝ)) →
      let q := binFailure X
      let start := binFlagCount 2 q + 3 * (l+5+max (A*n) (B*m))^3 * binFlagCount (3/2) q
      let repair := binFlagCount (4*c) q + binFlagCount (Fintype.card (u.W × v.W)) q +
        4 * binFlagCount 2 q
      ∀ j : ℕ, plainBlocks X Y j (m*((j-start)/(n+repair))) := by
  obtain ⟨M,hm⟩ := winPoly_uniform hx hy (by norm_num : (1:ℝ) < 2)
  obtain ⟨A,B,hb⟩ := winMoment_meets hx hy hu
  refine ⟨A,B,M,fun l => ?_⟩
  obtain ⟨N,hN,h⟩ := hm l
  refine ⟨N,hN,fun n m hn hm u v c hc hc' Ψ hΨ hq => ?_⟩
  have he := h n m hn hm u v c hc hc' Ψ hΨ hq
  rw [show c * 2 * 2 = 4*c by ring] at he
  have ha : 4*c ≤ (2:ℝ)^(l+2) := by rw [pow_add]; linarith
  obtain ⟨_,_,_,_,_,hd⟩ := hb n m u v Ψ _ _ he ha
  exact hd

end QuantumCommon
