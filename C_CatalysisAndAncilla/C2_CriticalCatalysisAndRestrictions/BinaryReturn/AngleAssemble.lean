import AngleTable

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def tagged (a : J → ℝ) (X : J → Matrix I I ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then (a x.2 : ℂ) * X x.2 x.1 y.1 else 0

def named (a : J → ℝ) (U : J → Matrix O O ℂ) : Matrix (J × O) (J × O) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then (a x.1 : ℂ) * U x.1 x.2 y.2 else 0

omit [Fintype O] [DecidableEq O] [DecidableEq I] [Fintype R] in
theorem tag_branch (M : J → J → R → Matrix O I ℂ)
    (X : J → Matrix I I ℂ) (a : J → ℝ) (j k : J) (r : R) (x y : O) :
    (taggedKraus M (j,k,r) * tagged a X * (taggedKraus M (j,k,r))ᴴ)
        (k,x) (k,y) = (a j : ℂ) * (M j k r * X j * (M j k r)ᴴ) x y := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,taggedKraus,tagged,ite_mul,mul_ite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

omit [Fintype O] [DecidableEq O] [DecidableEq I] in
theorem tag_action (M : J → J → R → Matrix O I ℂ)
    (X : J → Matrix I I ℂ) (a : J → ℝ) (U : J → Matrix O O ℂ)
    (h : ∀ k, ∑ j, a j • applyFamily (M j k) (X j) = a k • U k) :
    applyFamily (taggedKraus M) (tagged a X) = named a U := by
  ext ⟨k,x⟩ ⟨l,y⟩
  simp only [applyFamily,Matrix.sum_apply,Fintype.sum_prod_type,named,Matrix.of_apply]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro m _ hm
    simp [Matrix.mul_apply,taggedKraus,Ne.symm hm])]
  by_cases e : k = l
  · subst l
    have hk := congrArg (fun A : Matrix O O ℂ => A x y) (h k)
    simp only [applyFamily,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum] at hk
    simp only [tag_branch,ite_true,eq_self]
    exact hk
  simp [Matrix.mul_apply,taggedKraus,e,Ne.symm e]

omit [Fintype I] [DecidableEq I] in
theorem tagged_input (X : Matrix I I ℂ) (a : J → ℝ) (u : J → Bool → ℂ)
    (z w : I × J × Bool) :
    (X ⊗ₖ marked a u) z w = tagged a (input X u) ((z.1,z.2.2),z.2.1) ((w.1,w.2.2),w.2.1) := by
  obtain ⟨i,j,x⟩ := z
  obtain ⟨k,l,y⟩ := w
  by_cases e : j = l <;> simp [tagged,input,marked_entry,e]
  ring

omit [Fintype O] [DecidableEq O] in
theorem named_output (U : Matrix O O ℂ) (a : J → ℝ) (u : J → Bool → ℂ)
    (z w : J × Bool × O) :
    named a (output U u) z w = (marked a u ⊗ₖ U) ((z.1,z.2.1),z.2.2) ((w.1,w.2.1),w.2.2) := by
  obtain ⟨j,x,i⟩ := z
  obtain ⟨l,y,k⟩ := w
  by_cases e : j = l <;> simp [named,output,marked_entry,e,mul_assoc]

theorem assemble (p : Table X Y U V) : HasPureReturn X Y U V := by
  let e : (I × p.J × Bool) ≃ ((I × Bool) × p.J) :=
    ⟨fun z => ((z.1,z.2.2),z.2.1),fun z => (z.1.1,z.2,z.1.2),fun _ => rfl,fun _ => rfl⟩
  let f := (Equiv.prodAssoc p.J Bool O).symm
  have ne : Nonempty p.J := by
    by_contra h
    let _ : IsEmpty p.J := ⟨fun j => h ⟨j⟩⟩
    have q := p.ma
    simp at q
  obtain ⟨i⟩ := ne
  let x := fun j => slot j (p.u j)
  let y := fun j => slot j (p.v j)
  have g : PureFlags p.a p.b x y := by
    refine ⟨fun j => (p.ha j).le,fun j => (p.hb j).le,p.ma,p.mb,?_,?_,?_,
      ⟨i,p.ha i,p.hb i,by simp [x,y,slot_gram,p.nz i]⟩⟩
    · intro j k _ _
      by_cases h : j = k <;> simp [x,slot_gram,h,p.unitL]
    · intro j k _ _
      by_cases h : j = k <;> simp [y,slot_gram,h,p.unitR]
    intro j k _ _ h
    simp [x,y,slot_gram,h]
  have r : CommonChannel (tagged p.a (input X p.u)) (tagged p.b (input Y p.v))
      (named p.a (output U p.u)) (named p.b (output V p.v)) :=
    ⟨p.J × p.J × p.R,inferInstance,taggedKraus p.K,tagged_tp p.K p.left.tp,
      tag_action _ _ _ _ p.left.act,tag_action _ _ _ _ p.right.act⟩
  exact ⟨p.J,p.J × Bool,p.finite,p.dec,inferInstance,inferInstance,p.a,p.b,x,y,g,
    channel_comp (channel_reindex e (tagged_input X p.a p.u) (tagged_input Y p.b p.v))
      (channel_comp r (channel_reindex f (named_output U p.a p.u) (named_output V p.b p.v)))⟩

end FlagAngles
