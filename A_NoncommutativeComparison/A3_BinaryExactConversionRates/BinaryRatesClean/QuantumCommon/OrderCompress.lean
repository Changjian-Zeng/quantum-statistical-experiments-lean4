import QuantumCommon.OrderDomain
import QuantumCommon.OrderShortCompress
import QuantumCommon.OrderScaleFaceTilt
import QuantumCommon.OrderSourceSector
import QuantumCommon.OrderShortAux

/-! Compressing the second row to the maximal overlap eigenspace
and projecting it onto the support of the first row. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {E F U : Sq J} {c δ : ℝ}

omit [DecidableEq J] in
theorem domain_adj (he : E.PosSemidef) (hs : S.PosSemidef) (h : E*S=S) : S*E=S := by
  simpa only [conjTranspose_mul,he.1.eq,hs.1.eq] using congrArg Matrix.conjTranspose h

theorem domain_map_row (T : PositiveTP J (I × J))
    (ha : A.PosSemidef) (hx : 0 < x)
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hk : K.PosSemidef) (hek : E*K=K)
    (hs : S.PosSemidef) (hsk : supportedIn S K) :
    ((1:Sq I) ⊗ₖ E) * T.act S = T.act S := by
  have d := domain_trans (domain_map T hsk) (domain_of_scaled hx hA)
  apply domain_fix (T.positive _ hs) (ha.kronecker hk) d
  rw [← mul_kronecker_mul,Matrix.one_mul,hek]

theorem domain_compress_row (T : PositiveTP J (I × J))
    (ha : A.PosSemidef) (hx : 0 < x)
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hk : K.PosSemidef) (he : E.PosSemidef) (hee : E*E=E) (hek : E*K=K)
    (hke : supportedIn E K) (Y : Sq J) (hy : Y.PosSemidef) :
    ((1:Sq I) ⊗ₖ E) * T.act (E*Y*E) * ((1:Sq I) ⊗ₖ E) = T.act (E*Y*E) := by
  have hz := hy.mul_mul_conjTranspose_same E
  rw [he.1.eq] at hz
  have e := domain_map_row T ha hx hA hk hek hz (domain_trans (domain_of_cut hy he hee) hke)
  rw [e]
  exact domain_adj (PosSemidef.one.kronecker he) (T.positive _ hz) e

theorem domain_trace (hee : E*E=E) (hf : F.PosSemidef)
    (hs : S.PosSemidef) (hfs : F*S=S) (hwu : F*E*F*U=(c:ℂ) • U)
    (hu : U.PosSemidef) (hsu : supportedIn S U) :
    (E*S*E).trace.re = c*S.trace.re := by
  have h : (F*E*F - (c:ℂ) • (1:Sq J))*U=0 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,hwu,sub_self]
  have e := domain_fix (E:=1+(F*E*F - (c:ℂ) • (1:Sq J))) hs hu hsu
    (by rw [Matrix.add_mul, Matrix.one_mul,h, add_zero])
  rw [Matrix.add_mul,Matrix.one_mul,add_eq_left,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    sub_eq_zero] at e
  have e' : (E*S*E).trace = ((F*E*F)*S).trace := by
    rw [trace_mul_comm (E*S),← Matrix.mul_assoc,hee,
      Matrix.mul_assoc (F*E) F S,hfs,trace_mul_comm (F*E) S,← Matrix.mul_assoc,
      domain_adj hf hs hfs,trace_mul_comm]
  rw [e',e,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem domain_peak (T : PositiveTP J (I × J))
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (he : E.PosSemidef) (hee : E*E=E) (hek : E*K=K) (hke : supportedIn E K)
    (hf : F.PosSemidef) (hff : F*F=F) (hfl : F*L=L)
    (hu : U.PosSemidef) (hfu : F*U=U) (hwu : F*E*F*U=(c:ℂ) • U)
    (hD : ((c:ℂ) • F - F*E*F).PosSemidef) (hd : 0 < δ)
    (hgap : ((c:ℂ) • F - F*E*F + U - (δ:ℂ) • F).PosSemidef)
    (hs : S.PosSemidef) (hls : (L-S).PosSemidef) (hsu : supportedIn S U) :
    (((1:Sq I) ⊗ₖ E)*T.act S*((1:Sq I) ⊗ₖ E)=T.act (E*S*E)) ∧
      supportedIn (T.act S) ((1:Sq I) ⊗ₖ U) := by
  have hfix := domain_compress_row T ha hx hA hk he hee hek hke
  have hF := domain_map_row T hb hy hB hl hfl hs (domain_of_le hls)
  have hz := T.positive _ hs
  have hp := ((PosSemidef.one : (1:Sq I).PosSemidef).kronecker he).1
  have hp2 : ((1:Sq I) ⊗ₖ E)*((1:Sq I) ⊗ₖ E)=((1:Sq I) ⊗ₖ E) := by
    rw [← mul_kronecker_mul,hee,Matrix.one_mul]
  have hu' := (face_trace hee hf.1 hD hz hF).1
  have eh := domain_trace hee hf hs (domain_fix hs hu hsu hfu) hwu hu hsu
  have hh := short_compress_trace T hp hp2 he.1 hee hfix hs
  rw [eh,← T.trace_eq S] at hh
  have hdu : ((c:ℂ) • F - F*E*F)*U=0 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,hfu,hwu,sub_self]
  refine ⟨short_compress T hp hp2 he.1 hee hfix hs ?_,
    face_tilt hee hf.1 hff hD hu hdu hd hgap hz hF hh⟩
  rwa [eh,← T.trace_eq S]

end QuantumCommon
