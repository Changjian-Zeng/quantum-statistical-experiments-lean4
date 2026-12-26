import WeakRootLimit
import WeakAlignment
import WeakCorrect

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
variable {G : Type} [Fintype G] [DecidableEq G] {P Q ρ σ : Sq G}

theorem defect_proj {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (h : P.IsHermitian) (p : P * P = P) : (defect a P).PosDef := by
  have n := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,h.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,p,sub_self,sub_zero] at n
  have d := (Matrix.PosDef.one.smul (sub_pos.mpr hb)).add_posSemidef (n.smul ha.le)
  rw [defect,h.eq,p]
  rw [sub_smul,one_smul,smul_sub] at d
  convert d using 1
  abel

theorem corrects_all (hr : IsQuantumState ρ) (hs : IsQuantumState σ) : Corrects ρ σ := by
  obtain ⟨P,Q,hp,pp,ps,pd,hq,qq,pq,u,hf⟩ := weak_sections hr.1 hs.1
  obtain ⟨Y,yc,y,e⟩ := axis_choices hr hq qq hf
  have qp : Q*P = 0 := by
    simpa only [conjTranspose_mul,hp.eq,hq.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose pq
  have qs : Q * σ = 0 := by
    conv_lhs => rhs; rw [← ps]
    rw [← Matrix.mul_assoc,qp,Matrix.zero_mul]
  have sp : σ * P = σ := by
    simpa only [conjTranspose_mul,hp.eq,hs.1.1.eq] using congrArg Matrix.conjTranspose ps
  have pe : P * (σ + (1-P)) * Pᴴ = σ := by
    rw [hp.eq,Matrix.mul_add,ps,Matrix.mul_sub,Matrix.mul_one,pp,sub_self,add_zero,sp]
  have ju : (P+Q).IsHermitian := hp.add hq
  have uu : (P+Q)*(P+Q) = P+Q := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,pp,qq,pq,qp,add_zero,zero_add]
  let K := fun B => aligned P Q ρ B (Y ρ) (Y B)
  have kc : ContinuousAt K ρ :=
    (continuousAt_const (y := P+Q)).add
      (((continuousAt_const (y := ρ * Y ρ)).sub
        (((continuousAt_const (y := P+Q)).mul continuousAt_id).mul yc)).mul yc)
  have k0 : K ρ = P+Q := aligned_center u _
  have ke : K ρ * ρ * (K ρ)ᴴ = ρ := by
    rw [k0,u]
    simpa only [conjTranspose_mul,hr.1.1.eq] using congrArg Matrix.conjTranspose u
  intro d hd
  have ha := sub_pos.mpr hd.2
  have hb := sub_lt_self 1 hd.1
  have kp : (defect (1-d) (K ρ)).PosDef := by rw [k0]; exact defect_proj ha hb ju uu
  have t := correct_at hr hs hb ha pd pe kc ke kp
  rw [sub_sub_cancel] at t
  apply t
  filter_upwards [e] with B hB h
  have z := hB h
  have ks : K B * σ = σ := (aligned_left ρ (Y ρ) z qs).trans ps
  have sk : σ * (K B)ᴴ = σ := by
    simpa only [conjTranspose_mul,hs.1.1.eq] using congrArg Matrix.conjTranspose ks
  refine ⟨by rw [ks,sk],?_⟩
  have l : P * (ρ-K B*B*(K B)ᴴ) = ρ-K B*B*(K B)ᴴ :=
    aligned_difference hr.1.1 h.1.1 hq pp u y z
  let F := remainderAt (1-d) (K B) ρ σ B
  have pf : P*F = F := by
    have form : F = (1-d) • (ρ-K B*B*(K B)ᴴ) + d • σ - (defect (1-d) (K B)*B).trace • σ := by
      unfold F
      rw [remainderAt,firstMix,sub_sub_cancel,smul_sub]
      abel
    rw [form,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_smul,l,ps]
  have fh : F.IsHermitian := remainder_herm _ _ hr hs h
  change P*F*Pᴴ = F
  rw [pf]
  simpa only [conjTranspose_mul,fh.eq] using congrArg Matrix.conjTranspose pf

end ArcRates
#print axioms ArcRates.defect_proj
#print axioms ArcRates.corrects_all
