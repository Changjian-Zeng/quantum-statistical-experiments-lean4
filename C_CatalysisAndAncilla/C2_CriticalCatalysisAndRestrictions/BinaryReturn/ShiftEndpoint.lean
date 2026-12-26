import ShiftOrder
import ShiftBound

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


def witness (X Y E : Matrix I I ℂ) (a : ℝ) :=
  E.PosSemidef ∧ 0 ≤ a ∧ a < 1 ∧ (X*E).trace = 1 ∧ (Y*E).trace = a

theorem first_ray (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (p : Ratio X Y U V) (hd : 0 < d) (hd' : d < 1) :
    ∃ E a, witness X Y E a ∧ a • blend d U V ≤ V := by
  by_cases z : Exclusive X Y
  · obtain ⟨a,E,g⟩ := detect_exists hx z
    refine ⟨a⁻¹ • E,0,⟨g.good.smul (inv_pos.mpr g.pos).le,le_rfl,zero_lt_one,?_,?_⟩,?_⟩
    · rw [Matrix.mul_smul,trace_smul,g.left,Complex.real_smul,← Complex.ofReal_mul,
        inv_mul_cancel₀ g.pos.ne',Complex.ofReal_one]
    · rw [Matrix.mul_smul,trace_smul,g.right,smul_zero,Complex.ofReal_zero]
    simpa using hv.nonneg
  obtain ⟨r,hr,k,w,l⟩ := max_ratio hy tx ty ne
  obtain ⟨q,hq,g⟩ := lower_exists hx hy tx ty z
  have h := hq.trans_le (l q hq.le g)
  let c := 1-d+d*r
  have hc : 0 < c := add_pos (sub_pos.mpr hd') (mul_pos hd h)
  have a : r / c ≤ 1 := (div_le_one hc).mpr (by unfold c; nlinarith)
  have b : r < r / c := (lt_div_iff₀ hc).mpr (mul_lt_of_lt_one_right h (by unfold c; nlinarith))
  have v : 0 ≤ r / c := (div_pos h hc).le
  obtain ⟨E,u,e,j,o,x,y⟩ := ray_witness hx hy v (fun f => (not_le.mpr b) (l _ v f))
  refine ⟨E,u,⟨e,j,o.trans_le a,x,y⟩,?_⟩
  have m : r • blend d U V ≤ c • V := by
    rw [blend,smul_add,smul_comm r (1-d),show c = 1-d+d*r from rfl,add_smul,mul_smul]
    exact add_le_add (smul_le_smul_of_nonneg_left (p.1 _ hr w) (sub_nonneg.mpr hd'.le))
      (smul_comm r d V).le
  have t := smul_le_smul_of_nonneg_left m (inv_pos.mpr hc).le
  rw [inv_smul_smul₀ hc.ne',smul_smul,← div_eq_inv_mul] at t
  exact (smul_le_smul_of_nonneg_right o.le
    ((hu.smul (sub_nonneg.mpr hd'.le)).add (hv.smul hd.le)).nonneg).trans t

theorem second_ray (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hv : V.PosSemidef)
    (p : Ratio X Y U V) (hd : 0 < d) (hd' : d < 1) :
    ∃ F b, witness Y X F b ∧ b • V ≤ blend d U V := by
  obtain ⟨r,hr,k,w,l⟩ := max_ratio hx ty tx ne.symm
  let c := (1-d)*r+d
  have b : r < c := by unfold c; nlinarith
  have a : c < 1 := by unfold c; nlinarith
  have v : 0 ≤ c := hr.trans b.le
  obtain ⟨F,u,e,j,o,x,y⟩ := ray_witness hy hx v (fun f => (not_le.mpr b) (l _ v f))
  refine ⟨F,u,⟨e,j,o.trans a,x,y⟩,(smul_le_smul_of_nonneg_right o.le hv.nonneg).trans ?_⟩
  unfold c blend
  rw [add_smul,mul_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left (p.2 _ hr w) (sub_nonneg.mpr hd'.le)) le_rfl

theorem prepare_pair {F : Matrix I I ℂ} (x : witness X Y E a) (y : witness Y X F b)
    (l : a • U ≤ V) (u : b • V ≤ U) :
    ∃ G, Piece X Y G U V := by
  have p := (Piece.prepare (X:=X) (Y:=Y) x.1 (sub_nonneg.mpr u).posSemidef).add
    (Piece.prepare y.1 (sub_nonneg.mpr l).posSemidef)
  have h : 0 < 1-a*b := sub_pos.mpr
    (mul_lt_one_of_nonneg_of_lt_one_left x.2.1 x.2.2.1 y.2.2.1.le)
  rw [x.2.2.2.1,x.2.2.2.2,y.2.2.2.1,y.2.2.2.2,one_smul,one_smul,real_cast,real_cast] at p
  have a₀ : U - b • V + b • (V - a • U) = (1-a*b) • U := by module
  have b₀ : a • (U - b • V) + (V - a • U) = (1-a*b) • V := by module
  rw [a₀,b₀] at p
  have z := p.smul (inv_pos.mpr h).le
  rw [inv_smul_smul₀ h.ne',inv_smul_smul₀ h.ne'] at z
  exact ⟨_,z⟩

theorem endpoint_piece (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (g : ∀ s, WeakAt X Y U V V s) (hd : 0 < d) (hd' : d < 1) :
    ∃ G, Piece X Y G (blend d U V) V := by
  have p := weak_ratio hx hy tx ty g
  obtain ⟨E,a,x,l⟩ := first_ray hx hy ne tx ty hu hv p hd hd'
  obtain ⟨F,b,y,u⟩ := second_ray hx hy ne tx ty hv p hd hd'
  exact prepare_pair x y l u

end SlopeSufficiency
