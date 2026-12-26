import FlagRedirect

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R] {X Y : Matrix I I ℂ}
  {U V : Matrix O O ℂ} {a b : J → ℝ}

theorem complete (K : J → J → R → Matrix O I ℂ)
    (left : FlagRow a X U K) (right : FlagRow b Y V K)
    (joint : ∃ j, 0 < a j ∧ 0 < b j) : HasClassicalReturn X Y U V := by
  let S := Finset.univ.filter fun j => 0 < a j ∧ 0 < b j
  have ne : S.Nonempty := by
    obtain ⟨j,h⟩ := joint
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have active (j : J) (hj : j ∈ S) := (Finset.mem_filter.mp hj).2
  have off (l : ↥(Sᶜ)) : a l = 0 ∨ b l = 0 := by
    by_contra! z
    exact Finset.mem_compl.mp l.property (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(left.weights l).lt_of_ne z.1.symm,(right.weights l).lt_of_ne z.2.symm⟩)
  have x := traffic_flow K left
  have y := traffic_flow K right
  obtain ⟨A,hA,mA,cA⟩ := x.distribution ne
  obtain ⟨B,hB,mB,cB⟩ := y.distribution ne
  let D := fun l : ↥(Sᶜ) => if a l = 0 then B else A
  have hp (l : ↥(Sᶜ)) (k : S) : (D l k).PosSemidef := by
    unfold D
    split
    · exact hB k
    exact hA k
  have hm (l : ↥(Sᶜ)) : ∑ k, (D l k).trace.re = 1 := by
    by_cases h : a l = 0 <;> simp only [D,h,ite_true,ite_false,mA,mB]
  have cx (l : ↥(Sᶜ)) : a l = 0 ∨ D l = A := by
    by_cases h : a l = 0
    · exact Or.inl h
    exact Or.inr (ite_eq_right h)
  have cy (l : ↥(Sᶜ)) : b l = 0 ∨ D l = B :=
    (off l).elim (fun h => Or.inr (ite_eq_left h)) Or.inl
  let M := redirect K D
  obtain ⟨p,hp',mp,lp⟩ := normalize_row a S ne (fun j hj => (active j hj).1)
    (fun j k => applyFamily (M j k) X) U (redirect_row K D hp left.positive x A cA cx)
  obtain ⟨q,hq,mq,lq⟩ := normalize_row b S ne (fun j hj => (active j hj).2)
    (fun j k => applyFamily (M j k) Y) V (redirect_row K D hp right.positive y B cB cy)
  exact labels_iff.mp ⟨⟨S,R ⊕ (↥(Sᶜ) × R × O × O),p,q,M,hp',hq,mp,mq,
    redirect_tp K D hp hm (fun j => left.tp j (active j j.property).1),lp,lq⟩⟩

/-- Classical registers with at least one occupied common label. -/
def Sparse (X Y : Matrix I I ℂ) : Relation := fun _ _ _ U V =>
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (a b : J → ℝ),
    (∀ j, 0 ≤ a j) ∧ (∀ j, 0 ≤ b j) ∧ ∑ j, a j = 1 ∧ ∑ j, b j = 1 ∧
    (∃ j, 0 < a j ∧ 0 < b j) ∧
    CommonChannel (X ⊗ₖ labelState a) (Y ⊗ₖ labelState b)
      (labelState a ⊗ₖ U) (labelState b ⊗ₖ V)

theorem sparse_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    Sparse X Y O U V ↔ HasClassicalReturn X Y U V := by
  constructor
  · rintro ⟨J,fj,dj,p,q,hp,hq,_,_,e,R,fr,K,tp,left,right⟩
    exact complete (read K) ⟨hp,hx,tx,tu,fun j _ => read_tp K tp j,read_action K p X U left⟩
      ⟨hq,hy,ty,tv,fun j _ => read_tp K tp j,read_action K q Y V right⟩ e
  rintro ⟨J,fj,dj,p,q,hp,hq,mp,mq,c⟩
  have ne : Nonempty J := by
    by_contra h
    let _ : IsEmpty J := ⟨fun i => h ⟨i⟩⟩
    simp at mp
  obtain ⟨j⟩ := ne
  exact ⟨J,fj,dj,p,q,fun l => (hp l).le,fun l => (hq l).le,mp,mq,⟨j,hp j,hq j⟩,c⟩

theorem sparse_extended (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tv : V.trace = 1) :
    Extended (Sparse X Y) U V ↔ Extended (ClassicalPair X Y) U V := by
  unfold Extended
  apply forall_congr'
  intro δ
  apply forall_congr'
  intro _
  apply exists_congr
  intro D
  apply exists_congr
  intro f
  apply exists_congr
  intro d
  apply exists_congr
  intro W
  apply exists_congr
  intro T
  by_cases e : Wᴴ * W = 1
  · by_cases t : T.trace = 1
    · have v : (W * V * Wᴴ).trace = 1 := by rw [trace_mul_cycle,e,one_mul,tv]
      simp only [ClassicalPair,sparse_iff hx hy tx ty t v]
    simp [t]
  simp [e]

end FlagCompletion
