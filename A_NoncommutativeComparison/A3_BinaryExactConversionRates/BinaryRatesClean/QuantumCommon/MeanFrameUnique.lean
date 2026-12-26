import QuantumCommon.MeanBasic

/-! Independence of the simultaneous congruence frame. The two coordinate
changes on the left and right need not coincide. Their entries intertwine
the two scalar families, and hence also their geometric segments. -/
namespace QuantumCommon
open QCert Matrix
set_option maxHeartbeats 900000

theorem frame_entry {a b p q : ℝ} {z w : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (e₁ : z * (a:ℂ) = (p:ℂ) * w) (e₂ : z * (b:ℂ) = (q:ℂ) * w) (s : ℝ) :
    z * (edgeSeg a b s:ℂ) = (edgeSeg p q s:ℂ) * w := by
  by_cases hz : z = 0
  · by_cases hw : w = 0
    · simp [hz,hw]
    have h : p = 0 := by simpa [hz,hw] using e₁.symm
    simp [hz,h,edgeSeg]
  by_cases hw : w = 0
  · have h : a = 0 := by simpa [hz,hw] using e₁
    simp [hw,h,edgeSeg]
  have zeroPair {u v : ℝ} (e : z * (u:ℂ) = (v:ℂ) * w) : u = 0 ↔ v = 0 := by
    have h : z * (u:ℂ) = 0 ↔ (v:ℂ) * w = 0 := by rw [e]
    simpa [hz,hw] using h
  by_cases h₁ : a = 0
  · simp [edgeSeg,h₁,(zeroPair e₁).mp h₁]
  by_cases h₂ : b = 0
  · simp [edgeSeg,h₂,(zeroPair e₂).mp h₂]
  have p₀ : p ≠ 0 := mt (zeroPair e₁).mpr h₁
  have q₀ : q ≠ 0 := mt (zeroPair e₂).mpr h₂
  have e : z * ((b:ℂ) * p) = z * ((q:ℂ) * a) := by
    calc
      _ = z * b * p := by ring
      _ = q * w * p := by rw [e₂]
      _ = q * (p * w) := by ring
      _ = q * (z * a) := by rw [e₁]
      _ = _ := by ring
  have e' : b * p = q * a := by exact_mod_cast mul_left_cancel₀ hz e
  have er : b / a = q / p := (div_eq_div_iff h₁ p₀).mpr e'
  have h : 0 < a ∧ 0 < b := ⟨lt_of_le_of_ne ha (Ne.symm h₁),lt_of_le_of_ne hb (Ne.symm h₂)⟩
  have g : 0 < p ∧ 0 < q := ⟨lt_of_le_of_ne hp p₀.symm,lt_of_le_of_ne hq q₀.symm⟩
  simp only [edgeSeg,ite_eq_left h,ite_eq_left g,er,Complex.ofReal_mul]
  rw [← mul_assoc z,e₁]
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

theorem frame_transport {V W : Sq I} (hv : IsUnit V) (hw : IsUnit W) (a p : I → ℝ) :
    pairField V a = pairField W p ↔
    (W⁻¹ * V) * realDiag a = realDiag p * (Wᴴ * (V⁻¹)ᴴ) := by
  have hv' := V.isUnit_iff_isUnit_det.mp hv
  have hw' := W.isUnit_iff_isUnit_det.mp hw
  have v₁ : Vᴴ * (V⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul,Matrix.nonsing_inv_mul _ hv',conjTranspose_one]
  have v₂ : (V⁻¹)ᴴ * Vᴴ = 1 := by
    rw [← conjTranspose_mul,Matrix.mul_nonsing_inv _ hv',conjTranspose_one]
  change V * realDiag a * Vᴴ = W * realDiag p * Wᴴ ↔ _
  constructor
  · intro h
    have e := congrArg (fun Z : Sq I => W⁻¹ * Z * (V⁻¹)ᴴ) h
    simp only [Matrix.mul_assoc,v₁,Matrix.mul_one] at e ⊢
    rw [← Matrix.mul_assoc W⁻¹ W,Matrix.nonsing_inv_mul W hw',Matrix.one_mul] at e
    exact e
  · intro h
    have e := congrArg (fun Z : Sq I => W * Z * Vᴴ) h
    simp only [Matrix.mul_assoc,v₂,Matrix.mul_one] at e ⊢
    rw [← Matrix.mul_assoc W W⁻¹,Matrix.mul_nonsing_inv W hw',Matrix.one_mul] at e
    exact e

theorem hasMean_unique {A B M N : Sq I} {s : ℝ}
    (h : HasMean A B s M) (g : HasMean A B s N) : M = N := by
  obtain ⟨V,a,b,hv,ha,hb,ea,eb,em⟩ := h
  obtain ⟨W,p,q,hw,hp,hq,ep,eq,en⟩ := g
  rw [em,en]
  apply (frame_transport hv hw (fun i => edgeSeg (a i) (b i) s)
    (fun i => edgeSeg (p i) (q i) s)).mpr
  ext i j
  have e₁ := congrFun (congrFun ((frame_transport hv hw a p).mp (ea.symm.trans ep)) i) j
  have e₂ := congrFun (congrFun ((frame_transport hv hw b q).mp (eb.symm.trans eq)) i) j
  simp only [realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul] at e₁ e₂ ⊢
  exact frame_entry (ha j) (hb j) (hp i) (hq i) e₁ e₂ s

end QuantumCommon
