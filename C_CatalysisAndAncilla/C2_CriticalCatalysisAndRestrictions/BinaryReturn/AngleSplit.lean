import AngleGram

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]
  {x y : J → H → ℂ} {a b : J → ℝ}

omit [Fintype J] [DecidableEq J] in
theorem inner_swap (u v : H → ℂ) : rayInner v u = star (rayInner u v) := by
  simp [rayInner,star_sum,star_mul]

def splitLaw (a : J → ℝ) (f : J → Bool) (z : Bool × J) :=
  if z.1 = f z.2 then a z.2 else 0

omit [Fintype H] [DecidableEq J] in
theorem split_state (a : J → ℝ) (f : J → Bool) (x : J → H → ℂ) :
    rayState (splitLaw a f) (fun z => x z.2) = rayState a x := by
  rw [rayState,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [splitLaw,ite_smul]

omit [Fintype H] [DecidableEq J] in
theorem split_mass (a : J → ℝ) (f : J → Bool) :
    ∑ z, splitLaw a f z = ∑ j, a j := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [splitLaw]

omit [Fintype J] [DecidableEq J] in
theorem split_pos {f : J → Bool} {z : Bool × J} :
    0 < splitLaw a f z ↔ z.1 = f z.2 ∧ 0 < a z.2 := by
  by_cases e : z.1 = f z.2 <;> simp [splitLaw,e]

omit [Fintype J] in
theorem split_orth (f : J → Bool)
    (h : ∀ j k, 0 < a j → 0 < a k → rayInner (x j) (x k) = if j = k then 1 else 0)
    (z w : Bool × J) (p : 0 < splitLaw a f z) (q : 0 < splitLaw a f w) :
    rayInner (x z.2) (x w.2) = if z = w then 1 else 0 := by
  obtain ⟨i,hz⟩ := split_pos.mp p
  obtain ⟨j,hw⟩ := split_pos.mp q
  rw [h _ _ hz hw]
  have e : z.2 = w.2 ↔ z = w :=
    ⟨fun a => Prod.ext (i.trans ((congrArg f a).trans j.symm)) a,fun a => congrArg Prod.snd a⟩
  simp only [e]

def join (x y : J → H → ℂ) (j : J) : Bool :=
  if rayInner (x j) (y j) = 0 then true else false

theorem split_flags (h : PureFlags a b x y) :
    PureFlags (splitLaw a (fun _ => false)) (splitLaw b (join x y))
      (fun z => x z.2) (fun z => y z.2) ∧
    ∀ z, 0 < splitLaw a (fun _ => false) z → 0 < splitLaw b (join x y) z →
      rayInner (x z.2) (y z.2) ≠ 0 := by
  let f := fun _ : J => false
  let g := join x y
  refine ⟨⟨fun i => by unfold splitLaw; split; exact h.nonnegL _; exact le_rfl,
    fun i => by unfold splitLaw; split; exact h.nonnegR _; exact le_rfl,
    (split_mass a f).trans h.massL,(split_mass b g).trans h.massR,
    split_orth f h.left,split_orth g h.right,?_,?_⟩,?_⟩
  · intro z w hz hw ne
    obtain ⟨i,p⟩ := split_pos.mp hz
    obtain ⟨j,q⟩ := split_pos.mp hw
    by_cases e : z.2 = w.2
    · rw [e]
      by_contra r
      exact ne (Prod.ext (i.trans ((show false = join x y w.2 from by simp [join,r]).trans j.symm)) e)
    exact h.mixed _ _ p q e
  · obtain ⟨j,p,q,r⟩ := h.common
    exact ⟨(false,j),split_pos.mpr ⟨rfl,p⟩,split_pos.mpr ⟨by simp [join,r],q⟩,r⟩
  intro z p q e
  have u := (split_pos.mp p).1
  have v := (split_pos.mp q).1
  simp [join,e,u] at v

end FlagAngles
