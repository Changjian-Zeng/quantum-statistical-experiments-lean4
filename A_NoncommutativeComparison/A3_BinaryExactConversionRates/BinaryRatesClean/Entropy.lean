import Ends
import Petz

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
open Real Matrix Unitary
open scoped ComplexOrder
namespace QCert

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B U : Sq I} {M N : Sq J}

def mlog (A : Sq I) : Sq I := cfc Real.log A

/-- Umegaki relative entropy on faithful density operators. -/
def relative (A B : Sq I) : ℝ := (A * (mlog A - mlog B)).trace.re

theorem mlog_eq (h : A.IsHermitian) :
    mlog A = (h.eigenvectorUnitary : Sq I) * realDiag (fun i => log (h.eigenvalues i)) *
      (h.eigenvectorUnitary : Sq I)ᴴ :=
  h.cfc_eq Real.log

theorem mlog_of_diag (h : A.IsHermitian) (d : I → ℝ) (hu : Uᴴ * U = 1)
    (hu' : U * Uᴴ = 1) (hd : A = U * realDiag d * Uᴴ) :
    mlog A = U * realDiag (fun i => log (d i)) * Uᴴ := by
  rw [mlog_eq h]
  exact diag_unique h.eigenvalues d Real.log
    (coe_star_mul_self h.eigenvectorUnitary) (coe_mul_star_self h.eigenvectorUnitary)
    hu hu' (spec_eq h) hd

theorem mlog_blk (ha : A.PosDef) (hm : M.PosDef) :
    mlog (blk A M) = blk (mlog A) (mlog M) := by
  let W : Sq I := ha.1.eigenvectorUnitary
  let Z : Sq J := hm.1.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := coe_star_mul_self ha.1.eigenvectorUnitary
  have hw' : W * Wᴴ = 1 := coe_mul_star_self ha.1.eigenvectorUnitary
  have hz : Zᴴ * Z = 1 := coe_star_mul_self hm.1.eigenvectorUnitary
  have hz' : Z * Zᴴ = 1 := coe_mul_star_self hm.1.eigenvectorUnitary
  have h₁ : (blk W Z)ᴴ * (blk W Z) = 1 := by
    rw [blk_star,blk_mul,hw,hz]
    exact fromBlocks_one
  have h₂ : (blk W Z) * (blk W Z)ᴴ = 1 := by
    rw [blk_star,blk_mul,hw',hz']
    exact fromBlocks_one
  let d := ha.1.eigenvalues
  let e := hm.1.eigenvalues
  have hd : blk A M = blk W Z * realDiag (Sum.elim d e) * (blk W Z)ᴴ := by
    rw [← blk_realDiag,blk_star,blk_mul,blk_mul]
    exact congrArg₂ blk (spec_eq ha.1) (spec_eq hm.1)
  have hf : (fun i => log (Sum.elim d e i)) =
      Sum.elim (fun i => log (d i)) (fun j => log (e j)) := by
    funext i
    cases i <;> rfl
  rw [mlog_of_diag (blk_posDef ha hm).1 _ h₁ h₂ hd,hf,← blk_realDiag,blk_star,
    blk_mul,blk_mul,mlog_eq ha.1,mlog_eq hm.1]

theorem relative_blk (ha : A.PosDef) (hb : B.PosDef) (hm : M.PosDef) (hn : N.PosDef) :
    relative (blk A M) (blk B N) = relative A B + relative M N := by
  rw [relative,mlog_blk ha hm,mlog_blk hb hn,blk_sub,blk_mul,blk_trace,Complex.add_re]
  rfl

theorem mlog_scale (ha : A.PosDef) {w : ℝ} (hw : 0 < w) :
    mlog ((w:ℂ) • A) = (log w : ℂ) • (1 : Sq I) + mlog A := by
  let W : Sq I := ha.1.eigenvectorUnitary
  let d := ha.1.eigenvalues
  have hw₁ : Wᴴ * W = 1 := coe_star_mul_self ha.1.eigenvectorUnitary
  have hw₂ : W * Wᴴ = 1 := coe_mul_star_self ha.1.eigenvectorUnitary
  have hd : (w:ℂ) • A = W * realDiag (fun i => w*d i) * Wᴴ := by
    rw [diag_scale]
    exact congrArg (fun M : Sq I => (w:ℂ) • M) (spec_eq ha.1)
  have hdiag : realDiag (fun i => log (w*d i)) =
      (log w : ℂ) • (1 : Sq I) + realDiag (fun i => log (d i)) := by
    ext i j : 1
    by_cases he : i = j
    · subst j
      have hp : 0 < d i := ha.eigenvalues_pos i
      simp [realDiag,log_mul hw.ne' hp.ne']
    · simp [realDiag,he]
  rw [mlog_of_diag (scale_posDef ha hw).1 _ hw₁ hw₂ hd,hdiag,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hw₂,mlog_eq ha.1]

theorem relative_scale (ha : A.PosDef) (hb : B.PosDef) {w : ℝ} (hw : 0 < w) :
    relative ((w:ℂ) • A) ((w:ℂ) • B) = w * relative A B := by
  rw [relative,mlog_scale ha hw,mlog_scale hb hw,add_sub_add_left_eq_sub,
    Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem mlog_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mlog (two x y) = two (log x) (log y) := by
  rw [mlog_of_diag (U := (1 : Sq Bit)) (two_pos hx hy).1 ![x,y]]
  · simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    congr 1
    funext i
    fin_cases i <;> rfl
  · simp
  · simp
  · simp [two]

theorem mlog_tilt {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (hu : h ≤ 1) :
    mlog (tilt x y h) = tilt (log x) (log y) h := by
  have hp : (tilt x y h).PosDef := rot_pos hh hu (two_pos hx hy)
  have he : (turn h)ᴴ * turn h = 1 := by rw [turn_star,turn_sq hh hu]
  have he' : turn h * (turn h)ᴴ = 1 := by rw [turn_star,turn_sq hh hu]
  rw [mlog_of_diag hp.1 ![x,y] he he' rfl]
  change _ = turn h * realDiag ![log x,log y] * (turn h)ᴴ
  have e : (fun i : Bit => log (![x,y] i)) = ![log x,log y] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

theorem relative_reverse_tilt {x y h : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hh : 0 ≤ h) (hu : h ≤ 1) :
    relative (two x y) (tilt x y h) = tiltKL x y h := by
  rw [relative,mlog_two hx hy,mlog_tilt hx hy hh hu,two,realDiag,trace_fin_two,
    diagonal_mul,diagonal_mul,Matrix.sub_apply,Matrix.sub_apply,tilt00 hh hu,tilt11 hh hu]
  simp [two,realDiag,tiltKL,Complex.mul_re,Complex.mul_im]
  ring

theorem relative_tilt {x y h : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hh : 0 ≤ h) (hu : h ≤ 1) :
    relative (tilt x y h) (two x y) = tiltKL x y h := by
  have he : trace (tilt x y h * tilt (log x) (log y) h) =
      trace (two x y * two (log x) (log y)) := by
    change trace (rot h (two x y) * rot h (two (log x) (log y))) = _
    rw [rot_mul hh hu,rot_trace hh hu]
  rw [relative,mlog_two hx hy,mlog_tilt hx hy hh hu,Matrix.mul_sub,
    trace_sub,he,trace_fin_two,trace_fin_two]
  simp only [two,realDiag,mul_diagonal,tilt00 hh hu,tilt11 hh hu]
  simp [tiltKL,Complex.mul_re,Complex.mul_im]
  ring

theorem kl_reverse_right : relative rightS rightR = rightKL :=
  relative_reverse_tilt (x:=freq) (y:=rare) (h:=noise)
    (by norm_num [freq,rare,noise]) (by norm_num [rare,noise])
    (by norm_num [noise]) (by norm_num [noise])

theorem kl_forward_right : relative rightR rightS = rightKL :=
  relative_tilt (x:=freq) (y:=rare) (h:=noise)
    (by norm_num [freq,rare,noise]) (by norm_num [rare,noise])
    (by norm_num [noise]) (by norm_num [noise])

theorem kl_reverse_left : relative leftS leftR = leftKL := by
  have hp : 0 < noise := by norm_num [noise]
  have hq : 0 < 1-noise := by norm_num [noise]
  have hr : 0 < rare := by norm_num [rare,noise]
  have hf : 0 < freq := by norm_num [freq,rare,noise]
  have h₁ := two_pos hr hf
  have h₂ := two_pos hf hr
  have h₃ : (tilt large small (1/2)).PosDef :=
    rot_pos (h := 1/2) (by norm_num) (by norm_num) target_pos
  rw [leftS,leftR,relative_blk (scale_posDef target_pos hq) (scale_posDef h₃ hq)
    (scale_posDef h₂ hp) (scale_posDef h₁ hp), relative_scale target_pos h₃ hq,
    relative_scale h₂ h₁ hp,← tilt_one freq rare]
  rw [relative_reverse_tilt (x:=large) (y:=small) (by norm_num [large,noise])
    (by norm_num [small,noise]) (by norm_num) (by norm_num),
    relative_reverse_tilt hf hr (by norm_num) (by norm_num)]
  rfl

theorem kl_forward_left : relative leftR leftS = leftKL := by
  have hp : 0 < noise := by norm_num [noise]
  have hq : 0 < 1-noise := by norm_num [noise]
  have hr : 0 < rare := by norm_num [rare,noise]
  have hf : 0 < freq := by norm_num [freq,rare,noise]
  have h₁ := two_pos hr hf
  have h₂ := two_pos hf hr
  have h₃ : (tilt large small (1/2)).PosDef :=
    rot_pos (h := 1/2) (by norm_num) (by norm_num) target_pos
  rw [leftR,leftS,relative_blk (scale_posDef h₃ hq) (scale_posDef target_pos hq)
    (scale_posDef h₁ hp) (scale_posDef h₂ hp), relative_scale h₃ target_pos hq,
    relative_scale h₁ h₂ hp,← tilt_one freq rare]
  rw [relative_tilt (x:=large) (y:=small) (by norm_num [large,noise])
    (by norm_num [small,noise]) (by norm_num) (by norm_num),
    relative_tilt hf hr (by norm_num) (by norm_num)]
  rfl

end QCert
#print axioms QCert.mlog
#print axioms QCert.relative
#print axioms QCert.mlog_eq
#print axioms QCert.mlog_of_diag
#print axioms QCert.mlog_blk
#print axioms QCert.relative_blk
#print axioms QCert.mlog_scale
#print axioms QCert.relative_scale
#print axioms QCert.mlog_two
#print axioms QCert.mlog_tilt
#print axioms QCert.relative_reverse_tilt
#print axioms QCert.relative_tilt
#print axioms QCert.kl_reverse_right
#print axioms QCert.kl_forward_right
#print axioms QCert.kl_reverse_left
#print axioms QCert.kl_forward_left
