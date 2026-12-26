import FlagCenter

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {P A B : Matrix O O ℂ}

structure Frame (U V P : Matrix O O ℂ) : Prop where
  herm : Pᴴ = P
  idem : P*P = P
  sub : P ≤ 1
  left : P*U*P = U
  right : P*V*P = V
  face : InFace (U+V) P

theorem frame_exists (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1)
    (tv : V.trace = 1) : ∃ P, Frame U V P := by
  obtain ⟨D,W,r,_,hr,i,b,k⟩ := spectral_range (hu.add hv)
    (by rw [trace_add,tu,tv]; norm_num)
  let P := W * Wᴴ
  have herm : Pᴴ = P := by simp [P]
  have idem : P*P = P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc W Wᴴ W,i,Matrix.mul_one]
  have sub : P ≤ 1 := by
    have a := (posSemidef_conjTranspose_mul_self (1-P)).nonneg
    rwa [conjTranspose_sub,conjTranspose_one,herm,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,idem,sub_self,sub_zero,sub_nonneg] at a
  have z : r • P ≤ U+V := by
    have g := ((sub_nonneg.mpr b).posSemidef.mul_mul_conjTranspose_same W).nonneg
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      lift_face k (hu.add hv).isHermitian (show InFace (U+V) (U+V) from fun _ e => e),
      sub_nonneg] at g
    exact g
  refine ⟨P,herm,idem,sub,?_,?_,?_⟩
  · simpa only [P,Matrix.mul_assoc] using (restrict_pair hu hv W k).symm
  · simpa only [P,Matrix.mul_assoc] using
      (restrict_pair hv hu W (by rwa [add_comm])).symm
  intro M e
  have a := ((sub_nonneg.mpr z).posSemidef.mul_mul_conjTranspose_same M).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,e,Matrix.zero_mul,Matrix.mul_smul,Matrix.smul_mul,
    sub_nonneg] at a
  have p : P.PosSemidef := posSemidef_self_mul_conjTranspose W
  have y := le_antisymm a (smul_nonneg hr.le (p.mul_mul_conjTranspose_same M).nonneg)
  exact erase p M ((smul_eq_zero.mp y).resolve_left hr.ne')

def compress (P V A : Matrix O O ℂ) :=
  P * A * P + (A.trace - (P * A * P).trace) • V

omit [DecidableEq O] in
theorem compress_trace (tv : V.trace = 1) (P A : Matrix O O ℂ) :
    (compress P V A).trace = A.trace := by
  rw [compress,trace_add,trace_smul,tv,smul_eq_mul,mul_one,add_sub_cancel]

theorem compress_center (f : Frame U V P) (tv : V.trace = 1) (A : Matrix O O ℂ) :
    center V (compress P V A) = center V (P * A * P) := by
  rw [center,compress_trace tv,compress,center,sub_smul]
  abel

theorem compress_piece (f : Frame U V P) (hv : V.PosSemidef) (tv : V.trace = 1)
    (K : Matrix O I ℂ) :
    Piece X Y (Kᴴ*K) (compress P V (K*X*Kᴴ)) (compress P V (K*Y*Kᴴ)) := by
  let L := P*K
  let G := Kᴴ*K-Lᴴ*L
  have l (Z : Matrix I I ℂ) : L*Z*Lᴴ = P*(K*Z*Kᴴ)*P := by
    simp [L,conjTranspose_mul,f.herm,Matrix.mul_assoc]
  have g : G.PosSemidef := by
    have w := (sub_nonneg.mpr f.sub).posSemidef.conjTranspose_mul_mul_same K
    unfold G L
    rw [conjTranspose_mul,f.herm,Matrix.mul_assoc Kᴴ P,← Matrix.mul_assoc P P K,f.idem]
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc] using w
  have a : Piece X Y (Lᴴ*L) (L*X*Lᴴ) (L*Y*Lᴴ) :=
    ⟨Unit,inferInstance,fun _ => L,by simp⟩
  have e (Z : Matrix I I ℂ) : (Z*G).trace = (K*Z*Kᴴ).trace - (P*(K*Z*Kᴴ)*P).trace := by
    rw [← l,show G = Kᴴ*K-Lᴴ*L from rfl,Matrix.mul_sub,trace_sub,
      trace_mul_cycle' Z,trace_mul_cycle' Z,Matrix.mul_assoc K,Matrix.mul_assoc L]
  have t := a.add (Piece.reset g hv tv)
  rw [e,e,l,l,show Lᴴ*L + G = Kᴴ*K by unfold G; abel] at t
  exact t

end SlopeSufficiency
