import AngleMoving

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def input (X : Matrix I I ℂ) (u : J → Bool → ℂ) (j : J) := X ⊗ₖ ray (u j)
def output (U : Matrix O O ℂ) (u : J → Bool → ℂ) (j : J) := ray (u j) ⊗ₖ U

structure Table (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  R : Type
  [branches : Fintype R]
  a : J → ℝ
  b : J → ℝ
  u : J → Bool → ℂ
  v : J → Bool → ℂ
  K : J → J → R → Matrix (Bool × O) (I × Bool) ℂ
  ha : ∀ j, 0 < a j
  hb : ∀ j, 0 < b j
  ma : ∑ j, a j = 1
  mb : ∑ j, b j = 1
  unitL : ∀ j, rayInner (u j) (u j) = 1
  unitR : ∀ j, rayInner (v j) (v j) = 1
  nz : ∀ j, rayInner (u j) (v j) ≠ 0
  left : Row a (input X u) (output U u) K
  right : Row b (input Y v) (output V v) K

attribute [instance] Table.finite Table.dec Table.branches

omit [DecidableEq O] in
theorem block_row (a : J → ℝ) (u : J → Bool → ℂ)
    (hx : X.PosSemidef) (tx : X.trace = 1) (tu : U.trace = 1)
    (ha : ∀ j, 0 ≤ a j) (p : ∀ j, 0 < a j → rayInner (u j) (u j) = 1)
    (K : R → Matrix ((J × Bool) × O) (I × J × Bool) ℂ)
    (tp : ∑ r, (K r)ᴴ * K r = 1)
    (e : applyFamily K (X ⊗ₖ marked a u) = marked a u ⊗ₖ U) :
    Row a (input X u) (output U u) (block K) := by
  refine ⟨ha,fun j => hx.kronecker (posSemidef_vecMulVec_self_star _),?_,?_,
    block_tp K tp,block_action K a u e⟩
  · intro j h
    rw [input,trace_kronecker,tx,ray_trace (p j h),one_mul]
  intro j h
  rw [output,trace_kronecker,tu,ray_trace (p j h),one_mul]

theorem table_of_register (g : Register X Y U V)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    Nonempty (Table X Y U V) := by
  obtain ⟨R,f,K,tp,l,t⟩ := g.channel
  let S := Finset.univ.filter fun j => 0 < g.a j ∧ 0 < g.b j
  have ne : S.Nonempty := by
    obtain ⟨j,h⟩ := g.joint
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have pa (j : S) := (Finset.mem_filter.mp j.property).2.1
  have pb (j : S) := (Finset.mem_filter.mp j.property).2.2
  have empty (i : ↥(Sᶜ)) : g.a i = 0 ∨ g.b i = 0 := by
    by_contra! z
    exact Finset.mem_compl.mp i.property (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(g.ha i).lt_of_ne z.1.symm,(g.hb i).lt_of_ne z.2.symm⟩)
  have x := block_row g.a g.u hx tx tu g.ha g.unitL K tp l
  have y := block_row g.b g.v hy ty tv g.hb g.unitR K tp t
  obtain ⟨A,hA,mA,cA⟩ := x.distribution ne pa
  obtain ⟨B,hB,mB,cB⟩ := y.distribution ne pb
  let D := fun i : ↥(Sᶜ) => if g.a i = 0 then B else A
  have hp (i : ↥(Sᶜ)) (k : S) : (D i k).PosSemidef := by
    unfold D
    split
    · exact hB k
    exact hA k
  have hm (i : ↥(Sᶜ)) : ∑ k, (D i k).trace.re = 1 := by
    by_cases h : g.a i = 0 <;> simp only [D,h,ite_true,ite_false,mA,mB]
  have cx (i : ↥(Sᶜ)) : g.a i = 0 ∨ D i = A := by
    by_cases h : g.a i = 0
    · exact Or.inl h
    exact Or.inr (ite_eq_right h)
  have cy (i : ↥(Sᶜ)) : g.b i = 0 ∨ D i = B :=
    (empty i).elim (fun h => Or.inr (ite_eq_left h)) Or.inl
  obtain ⟨a,ha,ma,hx⟩ := normalized (block K) D hp hm ne pa x A cA cx
  obtain ⟨b,hb,mb,hy⟩ := normalized (block K) D hp hm ne pb y B cB cy
  exact ⟨⟨S,R ⊕ (↥(Sᶜ) × R × (Bool × O) × (Bool × O)),a,b,
    fun j => g.u j,fun j => g.v j,redirect (block K) D,ha,hb,ma,mb,
    fun j => g.unitL j (pa j),fun j => g.unitR j (pb j),fun j => g.nz j (pa j) (pb j),hx,hy⟩⟩

theorem table_of_pure (h : HasPureReturn X Y U V)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    Nonempty (Table X Y U V) :=
  (of_pure h).elim fun g => table_of_register g hx hy tx ty tu tv

end FlagAngles
