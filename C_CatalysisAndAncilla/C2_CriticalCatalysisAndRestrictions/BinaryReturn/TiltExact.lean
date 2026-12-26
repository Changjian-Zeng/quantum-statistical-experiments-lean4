import TiltReserve

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


variable {I O H G R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype R]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {A B : Matrix H H ℂ}
    {D E : Matrix G G ℂ} {s C : ℝ} {h : R → ℝ}


variable {F L : Matrix I I ℂ} {θ η c t d : ℝ}

omit [DecidableEq I] [DecidableEq O] in
theorem swap_piece {F : Matrix I I ℂ} (g : Piece X Y F U V) :
    Piece Y X F V U := by
  obtain ⟨R,f,K,l,r,u⟩ := g
  exact ⟨R,f,K,l,u,r⟩

theorem complete_channel (tx : X.trace = 1) (ty : Y.trace = 1)
    (v : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (p : Limited X Y U V C) (hc : 0 ≤ c) (e : c * C = 1-t)
    (f : F.PosSemidef) (l : L.PosSemidef)
    (sum : F+L ≤ (1-c) • (1 : Matrix I I ℂ))
    (x : (X*F).trace = (θ:ℂ)) (y : (Y*F).trace = 0)
    (u : (Y*L).trace = (η:ℂ)) (z : (X*L).trace = 0)
    (a : 0 < θ) (b : 0 < η) (m : 1-c-θ ≤ t) (n : 1-c-η ≤ t) :
    HasPureReturn X Y (blend t U V) V := by
  obtain ⟨H,fi,de,A,B,⟨w⟩,M,N,ch,r,s⟩ := p
  obtain ⟨pa,ta,pb,tb⟩ := w.density
  have g : Piece (X ⊗ₖ A) (Y ⊗ₖ B) 1 M N := ch
  have tm := g.mass.1
  have tn := g.mass.2
  rw [Matrix.mul_one,trace_kronecker,tx,ta,one_mul] at tm
  rw [Matrix.mul_one,trace_kronecker,ty,tb,one_mul] at tn
  obtain ⟨P,hp,tp,lp⟩ := reserve_row v pa ta tu tv tm r hc e m
  obtain ⟨Q,hq,tq,lq⟩ := reserve_row v pb tb tv tv tn s hc e n
  rw [blend_same] at lq
  let G := (1-c) • (1 : Matrix I I ℂ) - (F+L)
  have gr : G.PosSemidef := (sub_nonneg.mpr sum).posSemidef
  have gx : (X*G).trace = ((1-c-θ : ℝ):ℂ) := by
    simp only [G,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_add,trace_sub,
      trace_smul,trace_add,tx,x,z,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
      mul_one,add_zero]
  have gy : (Y*G).trace = ((1-c-η : ℝ):ℂ) := by
    simp only [G,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_add,trace_sub,
      trace_smul,trace_add,ty,y,u,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
      mul_one,zero_add]
  have cap : c • (1 : Matrix (I × H) (I × H) ℂ) + G ⊗ₖ (1 : Matrix H H ℂ) +
      (F ⊗ₖ (1 : Matrix H H ℂ) + L ⊗ₖ (1 : Matrix H H ℂ)) = 1 := by
    rw [add_assoc,← add_kronecker,← add_kronecker,show G+(F+L) = (1-c) • (1 : Matrix I I ℂ)
      from sub_add_cancel _ _,smul_kronecker,one_kronecker_one,← add_smul,
      add_sub_cancel,one_smul]
  have k := ((g.smul hc).add (idle (A:=A) (B:=B) v tv gr)).add
    ((exclusive_piece f x y ta tb a hp tp).add (swap_piece (exclusive_piece l u z tb ta b hq tq)))
  rw [cap,gx,gy,real_cast,real_cast,add_zero,zero_add,lp,lq] at k
  refine ⟨w.J,H,w.fin,w.dec,fi,de,w.a,w.b,w.x,w.y,w.flags,?_⟩
  rw [w.left,w.right]
  exact k

theorem reserve (tx : X.trace = 1) (ty : Y.trace = 1)
    (v : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (p : Limited X Y U V C) (hc : 0 ≤ c) (sc : c < 1) (e : c*C = 1-t)
    (f : Detect X Y F θ) (l : Detect Y X L η)
    (m : 1-c-((1-c)/2)*θ ≤ t) (n : 1-c-((1-c)/2)*η ≤ t) :
    HasPureReturn X Y (blend t U V) V := by
  let r := (1-c)/2
  have hr : 0 < r := half_pos (sub_pos.mpr sc)
  have s : r • F + r • L ≤ (1-c) • (1 : Matrix I I ℂ) := by
    have k := add_le_add (smul_le_smul_of_nonneg_left f.cap hr.le)
      (smul_le_smul_of_nonneg_left l.cap hr.le)
    rwa [← add_smul,show r+r = 1-c from add_halves _] at k
  apply complete_channel tx ty v tu tv p hc e (f.good.smul hr.le) (l.good.smul hr.le) s
    _ _ _ _ (mul_pos hr f.pos) (mul_pos hr l.pos) m n
  all_goals simp only [Matrix.mul_smul,trace_smul,f.left,f.right,l.left,l.right,
    smul_zero,Complex.real_smul,Complex.ofReal_mul]

end AngleAssembly