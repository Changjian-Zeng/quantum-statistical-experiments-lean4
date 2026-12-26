import QuantumCommon.WinPolyMove
import QuantumCommon.WinMesh
import QuantumCommon.WinNetNat

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Real
variable {I U V : Type} [Fintype U] [Fintype V]
    {P : U → Sq I} {Q : V → Sq I} {x : U → ℝ} {y : V → ℝ}
    {c L r : ℝ} {N : ℕ}

def WinSize (L r : ℝ) (N : ℕ) : Prop :=
  0 ≤ L ∧ 2 ≤ N ∧ 2*L+log r ≤ N ∧ (2*L+log r)^2 * exp 1 ≤ (N:ℝ)*log r

theorem winPoly_grid (hp : ∀ i, (P i).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (ht : ∑ i, P i = ∑ j, Q j)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hc : 0 < c) (hr : 1 < r)
    (hu : ∀ i, |log ((x i)⁻¹)| ≤ L)
    (hv : ∀ j, |log (c⁻¹ * (y j)⁻¹)| ≤ L)
    (hd : WinSize L r N)
    (h : ∀ q ∈ winNetNat N, WinSample P Q x y c (q:ℝ)) : WinMoment P Q x y (c*r*r) := by
  intro s hs hs' hn
  obtain ⟨hl,hN,hB,hE⟩ := hd
  obtain ⟨q,hm,hw,hsign⟩ := winNetNat_signed hN s ⟨hs,hs'⟩
  have he := (winNetNat_good hN q hm).2.2
  have hr' := zero_lt_one.trans hr
  have hn' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog := log_pos hr
  have h₁ : (2*L+log r)*|s-(q:ℝ)| ≤ 1 := by
    apply (mul_le_mul hB hw (abs_nonneg _) hn'.le).trans
    rw [mul_inv_cancel₀ hn'.ne']
  have h₂ : (2*L+log r)^2 * exp 1 * |s-(q:ℝ)| ≤ log r := by
    apply (mul_le_mul hE hw (abs_nonneg _) (by positivity)).trans
    rw [mul_comm (N:ℝ),mul_assoc,mul_inv_cancel₀ hn'.ne',mul_one]
  obtain ⟨d,hd,hmove⟩ := winPoly_move hr hsign h₁ h₂
  have ha := binEval_mono hp (fun i => (hmove (x i)⁻¹ (inv_pos.mpr (hx i))
    (by linarith [(abs_le.mp (hu i)).1]) (abs_le.mp (hu i)).2).1)
  have hb (j : V) :
      winSlope (d*r*(c*r*r)⁻¹*(y j)⁻¹) s ≤ winSlope (d*c⁻¹*(y j)⁻¹) (q:ℝ) := by
    have hy' : 0 < c⁻¹ * (y j)⁻¹ := mul_pos (inv_pos.mpr hc) (inv_pos.mpr (hy j))
    have hz := log_div hy'.ne' hr'.ne'
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hv j)
    have hz' := (hmove (c⁻¹ * (y j)⁻¹/r) (div_pos hy' hr') (by linarith) (by linarith)).2
    rw [show d*r*(c*r*r)⁻¹*(y j)⁻¹ = d*(c⁻¹*(y j)⁻¹/r) by
          field_simp,
        show d*c⁻¹*(y j)⁻¹ = d*r*(c⁻¹*(y j)⁻¹/r) by field_simp]
    exact hz'
  have htest := (winMesh_iff ht hx hy hc hd he).mp (h q hm)
  apply (winMesh_iff ht hx hy (by positivity : 0 < c*r*r) (mul_pos hd hr') hn).mpr
  simpa only [sub_add_sub_cancel] using (ha.add htest).add (binEval_mono hq hb)

end QuantumCommon
