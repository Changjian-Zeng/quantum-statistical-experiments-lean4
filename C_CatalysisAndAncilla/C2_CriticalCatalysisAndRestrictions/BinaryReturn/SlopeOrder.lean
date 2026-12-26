import SlopeWeak

noncomputable section
namespace FlagSlopes
open Matrix QuantumFlags FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1200000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

namespace Labels

variable (p : Labels X Y U V)

def swap : Labels Y X V U :=
  ⟨p.J,p.R,p.b,p.a,p.K,p.hb,p.ha,p.mb,p.ma,p.tp,p.right,p.left⟩

include p in
theorem preserve (hx : X.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (h : r • X ≤ Y) :
    r • U ≤ V := by
  have ne : (Finset.univ : Finset p.J).Nonempty := by
    by_contra h
    have k := p.ma
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at k
    exact zero_ne_one k
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun j => p.b j/p.a j) ne
  let d := p.b k / p.a k
  have dp : 0 ≤ d := (div_pos (p.hb k) (p.ha k)).le
  have bound (j : p.J) : d * p.a j ≤ p.b j :=
    (le_div_iff₀ (p.ha j)).mp (hk j (Finset.mem_univ _))
  have each (j : p.J) (l : p.R) :
      d • (r • (p.a j • (p.K j k l * X * (p.K j k l)ᴴ))) ≤
        p.b j • (p.K j k l * Y * (p.K j k l)ᴴ) := by
    let A := p.K j k l
    have g : r • (A * X * Aᴴ) ≤ A * Y * Aᴴ := by
      have u := ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same A).nonneg
      rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_nonneg] at u
    rw [smul_comm r,smul_smul]
    exact (smul_le_smul_of_nonneg_right (bound j)
      (smul_nonneg hr (hx.mul_mul_conjTranspose_same A).nonneg)).trans
        (smul_le_smul_of_nonneg_left g (p.hb j).le)
  have a : d • (r • (p.a k • U)) ≤ p.b k • V := by
    rw [← p.left k,← p.right k]
    simp only [Finset.smul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => each j l
  rw [smul_comm r,smul_smul,show d * p.a k = p.b k from div_mul_cancel₀ _ (p.ha k).ne'] at a
  have b := smul_le_smul_of_nonneg_left a (inv_pos.mpr (p.hb k)).le
  rwa [inv_smul_smul₀ (p.hb k).ne',inv_smul_smul₀ (p.hb k).ne'] at b

end Labels

def Ratio (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  (∀ r : ℝ, 0 ≤ r → r • X ≤ Y → r • U ≤ V) ∧
  (∀ r : ℝ, 0 ≤ r → r • Y ≤ X → r • V ≤ U)

theorem classical_ratio (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : HasClassicalReturn X Y U V) : Ratio X Y U V := by
  obtain ⟨p⟩ := labels_iff.mpr h
  exact ⟨fun _ => p.preserve hx, fun _ => p.swap.preserve hy⟩

end FlagSlopes
