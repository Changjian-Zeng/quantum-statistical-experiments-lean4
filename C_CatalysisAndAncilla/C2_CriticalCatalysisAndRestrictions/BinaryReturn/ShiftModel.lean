import ShiftEndpoint
import ShiftSupport

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ : ℝ} {T : Matrix O O ℂ}

structure Model (X Y E : Matrix I I ℂ) (U V T : Matrix O O ℂ)
    (p q α r δ : ℝ) : Prop where
  probe : Probe X Y E p q
  scale : 0 < α
  reserve : 0 < r
  free : α + 8*r < 1
  radius : 0 < δ
  adjust : ∀ L R : Matrix O O ℂ, L.IsHermitian → R.IsHermitian →
    InFace (U+V) L → InFace V R → ‖L‖ < δ → ‖R‖ < δ →
    Correctable p q r V (center V T - α • center V U + L) R

omit [DecidableEq O] in
theorem blend_center (tu : U.trace = 1) (tv : V.trace = 1) (d : ℝ) :
    center V (blend d U V) = (1-d) • center V U := by
  have z : center V V = 0 := by rw [center,tv,one_smul,sub_self]
  rw [blend,center_add,center_mul,center_mul,z,smul_zero,add_zero]

theorem model_exists (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (w : Ratio X Y U V)
    (hd : 0 < d) (b : d < 1) :
    ∃ E p q α r δ, Model X Y E U V (blend d U V) p q α r δ := by
  let r := d*(1-d)/16
  have hr : 0 < r := by unfold r; exact div_pos (mul_pos hd (sub_pos.mpr b)) (by norm_num)
  have cap : 1-d + 8*r < 1 := by unfold r; nlinarith
  by_cases e : Exclusive X Y
  · obtain ⟨p,E,a,hp,l⟩ := exclusive_probe hx e
    obtain ⟨δ,k,g⟩ := exclusive_near hp hr hu hv tu tv
    let α := (1-d)-p*(r/2)
    have u : 0 < α := by
      have z : r < 1-d := by unfold r; nlinarith [mul_lt_mul_of_pos_right b (sub_pos.mpr b)]
      unfold α
      nlinarith
    have c : α + 8*r < 1 := by unfold α; nlinarith
    refine ⟨E,p,0,α,r,δ,⟨a,u,hr,c,k,?_⟩⟩
    intro L R hl hj f j l m
    rw [blend_center tu tv,← sub_smul,show (1-d)-α = p*(r/2) by unfold α; ring,
      center,tu,one_smul]
    exact g L R hl hj f (face_chain (subface hu hv) j) j l m
  obtain ⟨E,p,q,k⟩ := probe_exists hx hy ne tx ty
  obtain ⟨x,g,a⟩ := lower_exists hx hy tx ty e
  have m := face_heredity hu (w.1 _ g.le a) g
  have f : InFace V (U+V) := by
    intro M t
    rw [Matrix.mul_add,m M t,t,add_zero]
  obtain ⟨δ,l,b₀⟩ := face_near p q hr hv tv
  refine ⟨E,p,q,1-d,r,δ,⟨k,sub_pos.mpr b,hr,cap,l,?_⟩⟩
  intro L R hl hj c j i u
  rw [blend_center tu tv,sub_self,zero_add]
  exact b₀ L R hl hj (face_chain f c) j i u

end SlopeSufficiency
