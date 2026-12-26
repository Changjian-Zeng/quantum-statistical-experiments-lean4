import ScoreChannel

noncomputable section
namespace FlagOrder
open Matrix FlagCriteria QuantumFlags FlagSlopes FlagCompletion FlagAngles
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1700000

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype J] [Nonempty J] [DecidableEq J]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

omit [DecidableEq J] [DecidableEq O] in
theorem normalized_row {u : Point → Bool → ℂ} {w : Point → ℝ} (p : J → Trial I O)
    (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (hw : ∀ x, 0 < w x) (unit : ∀ x, rayInner (u x) (u x) = 1)
    (hx : X.PosSemidef) (tx : X.trace = 1) (tu : U.trace = 1)
    (h : Balance w u X U p a) :
    ∃ b : J → ℝ, (∀ i, 0 < b i) ∧ (∑ i, b i) = 1 ∧
      Row b (input X (fun j => u (p j).start)) (output U (fun j => u (p j).start))
        (operators p a) := by
  let m := fun i => a i*w (p i).start
  have pm (i) : 0 < m i := mul_pos (ha i) (hw _)
  have total := Finset.sum_pos (s:=Finset.univ) (fun i _ => pm i) Finset.univ_nonempty
  let c := (∑ i, m i)⁻¹
  have pos (i) := mul_pos (inv_pos.mpr total) (pm i)
  refine ⟨fun i => c*m i,pos,?_,fun i => (pos i).le,?_,?_,?_,operators_tp p a ha,?_⟩
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ total.ne'
  · exact fun i => hx.kronecker (posSemidef_vecMulVec_self_star _)
  · intro i _
    rw [input,trace_kronecker,tx,ray_trace (unit _),one_mul]
  · intro i _
    rw [output,trace_kronecker,tu,ray_trace (unit _),one_mul]
  intro k
  simp only [mul_smul c,← Finset.smul_sum]
  exact congrArg (fun A => c • A) (allocation p a ha h k)

omit [DecidableEq O] in
theorem sufficient (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Pass X Y U V) : Nonempty (Table X Y U V) := by
  classical
  obtain ⟨J,f,ne,p,a,ha,eq⟩ := (alternative _).mpr h
  obtain ⟨left,right⟩ := (both_iff _ _).mp eq
  obtain ⟨b,pb,mb,hb⟩ := normalized_row p a ha (fun _ => one_pos) Point.left hx tx tu left
  obtain ⟨c,pc,mc,hc⟩ := normalized_row p a ha Point.pos Point.right hy ty tv right
  exact ⟨⟨J,Σ j, (p j).R,b,c,fun j => (p j).start.u,fun j => (p j).start.v,
    operators p a,pb,pc,mb,mc,fun j => (p j).start.left,fun j => (p j).start.right,
    fun j => (p j).start.common,hb,hc⟩⟩

theorem exact_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn X Y U V ↔ Pass X Y U V := by
  rw [table_iff hx hy tx ty tu tv]
  exact ⟨fun h => h.elim necessary,sufficient hx hy tx ty tu tv⟩

theorem perturbation (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (tu : U.trace = 1)
    (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Approximate (fun T => Pass X Y T V) U := by
  rw [pure_iff hu tu]
  constructor <;> intro h δ hd <;> obtain ⟨T,t,r,b,g⟩ := h δ hd
  · exact ⟨T,t,r,b,(exact_iff hx hy tx ty r tv).mp g⟩
  exact ⟨T,t,r,b,(exact_iff hx hy tx ty r tv).mpr g⟩

end FlagOrder