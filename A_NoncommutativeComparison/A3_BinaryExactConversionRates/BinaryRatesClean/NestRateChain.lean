import Mathlib

noncomputable section
namespace NestOrder
open scoped ENNReal
open Set
set_option maxHeartbeats 1400000
variable {M : Type*} [AddCommMonoid M]

abbrev Law (M : Type*) := M → M → Prop

structure Order (P : Law M) : Prop where
  refl : ∀ x, P x x
  join : ∀ {x y z t}, P x y → P z t → P (x+z) (y+t)
  cut : ∀ {x y z}, P (x+z) (y+z) → P x y

variable {P : Law M} {x y z t : M}

theorem Order.trans (o : Order P) (a : P x y) (b : P y z) : P x z :=
  o.cut (z:=y) (by simpa only [add_comm y z] using o.join a b)

theorem Order.many (o : Order P) (a : P x y) (n : ℕ) : P (n • x) (n • y) := by
  induction n with
  | zero => simp only [zero_smul]; exact o.refl _
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact o.join ih a

def step (P : Law M) (a b : M) : Law M := fun x y => ∃ n : ℕ, P (x+n•b) (y+n•a)

theorem inside (P : Law M) (a b : M) : P ≤ step P a b :=
  fun _ _ h => ⟨0,by simpa using h⟩

theorem extend (o : Order P) (a b : M) : Order (step P a b) := by
  refine ⟨fun x => inside P a b x x (o.refl _),?_,?_⟩
  · rintro x y z t ⟨m,h⟩ ⟨n,g⟩
    refine ⟨m+n,?_⟩
    rw [add_smul,add_smul,add_add_add_comm x z,add_add_add_comm y t]
    exact o.join h g
  · rintro x y z ⟨m,h⟩
    exact ⟨m,o.cut (z:=z) (by rwa [add_right_comm x,add_right_comm y])⟩

def Avoids (P : Law M) (x y : M) : Prop := ∀ n : ℕ, 0 < n → ¬ P (n•x) (n•y)

theorem either_step (o : Order P) (h : Avoids P x y) (a b : M) :
    Avoids (step P a b) x y ∨ Avoids (step P b a) x y := by
  by_contra! g
  obtain ⟨u,v⟩ := g
  unfold Avoids at u v
  push Not at u v
  obtain ⟨m,p,k,l⟩ := u
  obtain ⟨n,q,r,s⟩ := v
  by_cases w : k = 0
  · exact h m p (by simpa [w] using l)
  apply h (r*m+k*n) (Nat.add_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero w) q))
  have e := o.join (o.many l r) (o.many s k)
  simp only [smul_add,smul_smul, Nat.mul_comm r k] at e
  rw [add_add_add_comm,add_add_add_comm ((r*m)•y),add_comm ((k*r)•a) ((k*r)•b)] at e
  rw [add_smul,add_smul]
  exact o.cut e

theorem total_order (o : Order P) (h : Avoids P x y) :
    ∃ Q : Law M, P ≤ Q ∧ Order Q ∧ Avoids Q x y ∧ ∀ a b, Q a b ∨ Q b a := by
  let S := {Q : Law M | P ≤ Q ∧ Order Q ∧ Avoids Q x y}
  have ub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ Q ∈ S, ∀ R ∈ c, R ≤ Q := by
    intro c sub ch
    rcases c.eq_empty_or_nonempty with e|⟨R,r⟩
    · exact ⟨P,⟨le_rfl,o,h⟩,by simp [e]⟩
    let Q : Law M := fun a b => ∃ R ∈ c, R a b
    refine ⟨Q,⟨fun a b e => ⟨R,r,(sub r).1 a b e⟩,⟨fun a => ⟨R,r,(sub r).2.1.refl _⟩,?_,?_⟩,?_⟩,
      fun T t a b e => ⟨T,t,e⟩⟩
    · rintro i j a b ⟨U,u,g⟩ ⟨V,v,f⟩
      rcases ch.total u v with l|l
      · exact ⟨V,v,(sub v).2.1.join (l _ _ g) f⟩
      · exact ⟨U,u,(sub u).2.1.join g (l _ _ f)⟩
    · rintro i j a ⟨U,u,g⟩
      exact ⟨U,u,(sub u).2.1.cut g⟩
    · rintro n p ⟨U,u,g⟩
      exact (sub u).2.2 n p g
  obtain ⟨Q,⟨l,v,w⟩,max⟩ := zorn_le₀ S ub
  refine ⟨Q,l,v,w,fun a b => ?_⟩
  have ext (i j : M) (k : Avoids (step Q i j) x y) : Q i j := by
    have f := inside Q i j
    exact max (y:=step Q i j) ⟨l.trans f,extend v i j,k⟩ f i j
      ⟨1,by simp only [one_smul,add_comm j i]; exact v.refl _⟩
  exact (either_step v w a b).imp (ext a b) (ext b a)

end NestOrder
#print axioms NestOrder.Law
#print axioms NestOrder.Order
#print axioms NestOrder.Order.trans
#print axioms NestOrder.Order.many
#print axioms NestOrder.step
#print axioms NestOrder.inside
#print axioms NestOrder.extend
#print axioms NestOrder.Avoids
#print axioms NestOrder.either_step
#print axioms NestOrder.total_order
