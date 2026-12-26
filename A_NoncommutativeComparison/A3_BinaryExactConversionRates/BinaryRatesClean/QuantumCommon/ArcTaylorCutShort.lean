import QuantumCommon.ArcTaylorCutGram

/-! A shorter weighted word test using the smaller of the two
matrix dimensions. A word and its adjoint have the same length. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 900000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : τ → Sq I} {Y : τ → Sq J} {u : τ} {n m : ℕ}
  {A C : Sq I} {B D : Sq J}

inductive ArcTaylorBounded (X : τ → Sq I) (Y : τ → Sq J) (u : τ) (n : ℕ) :
    Sq I → Sq J → Prop
  | word (l : List (τ × ℤ)) (h : l.length ≤ n) :
      ArcTaylorBounded X Y u n (indexWord (arcRootLetter X u) l) (indexWord (arcRootLetter Y u) l)
  | add {A C : Sq I} {B D : Sq J} : ArcTaylorBounded X Y u n A B → ArcTaylorBounded X Y u n C D →
      ArcTaylorBounded X Y u n (A+C) (B+D)
  | smul (c : ℂ) {A : Sq I} {B : Sq J} : ArcTaylorBounded X Y u n A B → ArcTaylorBounded X Y u n (c • A) (c • B)

theorem ArcTaylorBounded.one : ArcTaylorBounded X Y u n 1 1 := .word [] (Nat.zero_le _)

theorem ArcTaylorBounded.zero : ArcTaylorBounded X Y u n 0 0 := by
  simpa using (ArcTaylorBounded.smul (X := X) (Y := Y) (u := u) (n := n) 0 .one)

theorem ArcTaylorBounded.mono (h : ArcTaylorBounded X Y u n A B) (hn : n ≤ m) :
    ArcTaylorBounded X Y u m A B := by
  induction h with
  | word l hl => exact .word l (hl.trans hn)
  | add _ _ a b => exact .add a b
  | smul c _ a => exact .smul c a

theorem ArcTaylorBounded.mul (h : ArcTaylorBounded X Y u n A B)
    (g : ArcTaylorBounded X Y u m C D) : ArcTaylorBounded X Y u (n+m) (A*C) (B*D) := by
  induction h with
  | word l hl =>
    induction g with
    | word k hk =>
      have he : (l++k).length ≤ n+m := by rw [List.length_append]; exact Nat.add_le_add hl hk
      simpa only [indexWord,List.map_append,List.prod_append] using
        ArcTaylorBounded.word (X := X) (Y := Y) (u := u) (l++k) he
    | add _ _ a b => rw [Matrix.mul_add,Matrix.mul_add]; exact .add a b
    | smul c _ a => rw [Matrix.mul_smul,Matrix.mul_smul]; exact .smul c a
  | add _ _ a b => rw [Matrix.add_mul,Matrix.add_mul]; exact .add a b
  | smul c _ a => rw [Matrix.smul_mul,Matrix.smul_mul]; exact .smul c a

private theorem arcTaylorCut_adjoint (hx : ∀ i, State (X i)) (u : τ) (l : List (τ × ℤ)) :
    (indexWord (arcRootLetter X u) l)ᴴ =
      indexWord (arcRootLetter X u) (l.reverse.map (fun e => (e.1,-e.2))) := by
  induction l with
  | nil => exact conjTranspose_one
  | cons e l ih =>
    have he : (arcRootLetter X u e)ᴴ = arcRootLetter X u (e.1,-e.2) := by
      simp only [arcRootLetter,arcRootShift,conjTranspose_mul,
        (mpow_posDef (hx u).1 _).1.eq,(indexRelative_pos (hx u).1 (hx e.1).1).1.eq,
        Int.cast_neg,neg_neg,Matrix.mul_assoc]
    simpa only [indexWord,List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,
      List.prod_append,List.map_nil,List.prod_nil,Matrix.mul_one,conjTranspose_mul,he]
      using congrArg (fun Z => Z * arcRootLetter X u (e.1,-e.2)) ih

theorem ArcTaylorBounded.star (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h : ArcTaylorBounded X Y u n A B) : ArcTaylorBounded X Y u n Aᴴ Bᴴ := by
  induction h with
  | word l hl =>
    rw [arcTaylorCut_adjoint hx,arcTaylorCut_adjoint hy]
    exact .word _ (by simpa using hl)
  | add _ _ a b => rw [conjTranspose_add,conjTranspose_add]; exact .add a b
  | smul c _ a => rw [conjTranspose_smul,conjTranspose_smul]; exact .smul _ a

theorem ArcTaylorBounded.trace
    (he : ∀ l : List (τ × ℤ), l.length ≤ n → arcRootShifted X u l = arcRootShifted Y u l)
    (h : ArcTaylorBounded X Y u n A B) : (A * X u).trace = (B * Y u).trace := by
  induction h with
  | word l hl => exact he l hl
  | add _ _ a b => rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,a,b]
  | smul c _ a => rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,a]

def arcTaylorSpace (X : τ → Sq I) (Y : τ → Sq J) (u : τ) (n : ℕ) :
    Submodule ℂ (Sq I × Sq J) where
  carrier := {p | ArcTaylorBounded X Y u n p.1 p.2}
  zero_mem' := ArcTaylorBounded.zero
  add_mem' := fun h g => ArcTaylorBounded.add h g
  smul_mem' := fun c _ h => ArcTaylorBounded.smul c h

private theorem arcTaylorCut_faithful (hr : A.PosDef) (h : (Cᴴ * C * A).trace = 0) : C = 0 := by
  have he := (positive_trace_product (Matrix.posSemidef_conjTranspose_mul_self C)
    hr.posSemidef).2.mp h
  have hz : Cᴴ * C = 0 := hr.isUnit.mul_right_cancel (he.trans (Matrix.zero_mul A).symm)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hz,trace_zero])

theorem arcTaylorCut_space_bound (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l : List (τ × ℤ), l.length ≤ 2*n → arcRootShifted X u l = arcRootShifted Y u l) :
    finrank ℂ (arcTaylorSpace X Y u n) ≤ min (Fintype.card I ^ 2) (Fintype.card J ^ 2) := by
  apply arcTaylorCut_projections
  intro p hp
  have h : ArcTaylorBounded X Y u n p.1 p.2 := hp
  rw [two_mul] at he
  have hg := ((h.star hx hy).mul h).trace he
  constructor
  · intro ha
    rw [ha,Matrix.mul_zero,Matrix.zero_mul,trace_zero] at hg
    exact arcTaylorCut_faithful (hy u).1 hg.symm
  · intro hb
    rw [hb,Matrix.mul_zero,Matrix.zero_mul,trace_zero] at hg
    exact arcTaylorCut_faithful (hx u).1 hg

private theorem arcTaylorCut_stable_below {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (F : ℕ → Submodule ℂ E) (hf : Monotone F)
    (h0 : 0 < finrank ℂ (F 0)) (hn : finrank ℂ (F n) ≤ n) :
    ∃ k < n, F k = F (k+1) := by
  by_contra! h
  have he (k : ℕ) (hk : k ≤ n) : k < finrank ℂ (F k) := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hs := lt_of_le_of_ne (hf (Nat.le_succ k)) (h k hk)
      have hi := ih (by omega)
      have hh := Submodule.finrank_lt_finrank_of_lt hs
      exact Nat.lt_of_le_of_lt hi hh
  exact (not_lt_of_ge hn) (he _ le_rfl)

theorem arcTaylorCut_short (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l : List (τ × ℤ),
      l.length ≤ 2 * min (Fintype.card I ^ 2) (Fintype.card J ^ 2) →
      arcRootShifted X u l = arcRootShifted Y u l)
    (l : List (τ × ℤ)) : arcRootShifted X u l = arcRootShifted Y u l := by
  let d := min (Fintype.card I ^ 2) (Fintype.card J ^ 2)
  let W := arcTaylorSpace X Y u
  have hm : Monotone W := fun _ _ h _ hv => ArcTaylorBounded.mono hv h
  have h0 : 0 < finrank ℂ (W 0) := by
    let z : W 0 := ⟨(1,1),ArcTaylorBounded.one⟩
    apply (Module.finrank_pos_iff_of_free ℂ (W 0)).mpr
    refine ⟨⟨z,0,?_⟩⟩
    intro h
    have h1 : (1 : Sq I) = 0 := congrArg (fun v : W 0 => v.val.1) h
    have ht := (hx u).2
    rw [← Matrix.one_mul (X u),h1,Matrix.zero_mul,trace_zero] at ht
    exact zero_ne_one ht
  have hd : finrank ℂ (W d) ≤ d := arcTaylorCut_space_bound hx hy he
  obtain ⟨k,hk,h⟩ := arcTaylorCut_stable_below W hm h0 hd
  have hall : ArcTaylorBounded X Y u k
      (indexWord (arcRootLetter X u) l) (indexWord (arcRootLetter Y u) l) := by
    induction l with
    | nil => exact .one
    | cons e l ih =>
      have hz : ArcTaylorBounded X Y u 1 (arcRootLetter X u e) (arcRootLetter Y u e) := by
        simpa [indexWord] using ArcTaylorBounded.word (X := X) (Y := Y) (u := u) [e]
          (show [e].length ≤ 1 by simp)
      have hx' : W (1+k) ≤ W k := by rw [Nat.add_comm,← h]
      exact hx' (show (arcRootLetter X u e * indexWord (arcRootLetter X u) l,
        arcRootLetter Y u e * indexWord (arcRootLetter Y u) l) ∈ W (1+k) from hz.mul ih)
  exact hall.trace fun a ha => he a (ha.trans (by change k ≤ 2*d; omega))

end QuantumCommon
