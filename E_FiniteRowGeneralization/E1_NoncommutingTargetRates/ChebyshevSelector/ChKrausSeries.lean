import ChKrausDegree

namespace ChebyshevSelector
open Polynomial Finset
variable {D : Type} [DecidableEq D] {d k : ℕ} {f g : Finset D → ℝ}

def Squares (d : ℕ) (u : Finset D → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (r : I → Finset D → ℝ),
    (∀ i, Low d (r i)) ∧ ∀ A, ∑ i, (r i A)^2 = u A

theorem Squares.mono (hf : Squares d f) (h : d ≤ k) : Squares k f := by
  obtain ⟨I,hI,r,hr,he⟩ := hf
  exact ⟨I,hI,r,fun i => (hr i).mono h,he⟩

theorem Squares.single (hf : Low d f) : Squares d (fun A => (f A)^2) :=
  ⟨Unit,inferInstance,fun _ => f,fun _ => hf,fun _ => by simp⟩

theorem Squares.one : Squares (D := D) 0 (fun _ => 1) := by
  simpa only [one_pow] using Squares.single (Low.const (D := D) 1)

theorem Squares.mul (hf : Squares d f) (hg : Squares k g) :
    Squares (d+k) (fun A => f A*g A) := by
  obtain ⟨I,hI,r,hr,he⟩ := hf
  obtain ⟨J,hJ,t,ht,hg'⟩ := hg
  refine ⟨I × J,inferInstance,fun i A => r i.1 A * t i.2 A,
    fun i => (hr i.1).mul (ht i.2),?_⟩
  intro A
  dsimp only
  rw [Fintype.sum_prod_type,← he,← hg']
  simp only [mul_pow,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem Squares.sum {I : Type} [Fintype I] (u : I → Finset D → ℝ)
    (h : ∀ i, Squares d (u i)) : Squares d (fun A => ∑ i, u i A) := by
  choose J hj r hr he using h
  let _ := hj
  refine ⟨Σ i, J i,inferInstance,fun i => r i.1 i.2,fun i => hr i.1 i.2,?_⟩
  intro A
  rw [Fintype.sum_sigma]
  exact Fintype.sum_congr _ _ (fun i => he i A)

variable [Fintype D]

theorem squares_left {e : ℕ} (he : e ≤ 1) :
    Squares (D := D) e (fun A => (A.card : ℝ)^e) := by
  interval_cases e
  · simp only [pow_zero]
    exact Squares.one
  refine ⟨D,inferInstance,fun j A => if j ∈ A then 1 else 0,Low.slot,?_⟩
  intro A
  simp only [ite_pow,one_pow,show (0:ℝ)^2 = 0 by norm_num,pow_one,sum_slots]

theorem squares_right {e : ℕ} (he : e ≤ 1) :
    Squares (D := D) e (fun A => ((Fintype.card D:ℝ) - A.card)^e) := by
  interval_cases e
  · simp only [pow_zero]
    exact Squares.one
  refine ⟨D,inferInstance,fun j A => 1 - (if j ∈ A then 1 else 0),
    fun j => ((Low.const 1).mono zero_le_one).sub (Low.slot j),?_⟩
  intro A
  have hh (j : D) :
      (1 - (if j ∈ A then (1:ℝ) else 0))^2 = 1 - (if j ∈ A then 1 else 0) := by
    split <;> simp
  simp only [hh,sum_sub_distrib,sum_slots,pow_one,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem squares_eval (s : ℝ) (z : ℝ[X])
    (hz : ∀ t ∈ Set.Icc s (s + Fintype.card D), 0 ≤ z.eval t) :
    Squares (D := D) z.natDegree (fun A => z.eval (s + A.card)) := by
  by_cases hD : Fintype.card D = 0
  · have h0 : 0 ≤ z.eval s := hz s ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    refine ⟨Unit,inferInstance,fun _ _ => Real.sqrt (z.eval s),
      fun _ => (Low.const _).mono (Nat.zero_le _),?_⟩
    intro A
    have ha : A.card = 0 := Nat.eq_zero_of_le_zero (A.card_le_univ.trans_eq hD)
    simp [ha,Real.sq_sqrt h0]
  have hs : s < s + Fintype.card D := lt_add_of_pos_right s
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))
  obtain ⟨N,e,f,p,hp,he⟩ := interval_sos hs z hz
  have hev (A : Finset D) : z.eval (s + A.card) =
      ∑ i, (A.card:ℝ)^(e i) * ((Fintype.card D:ℝ) - A.card)^(f i) *
        ((p i).eval (s + A.card))^2 := by
    rw [he,eval_finsetSum]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,add_sub_add_left_eq_sub]
  simp only [hev]
  refine Squares.sum (fun i A => (A.card:ℝ)^(e i) * ((Fintype.card D:ℝ) - A.card)^(f i) *
    ((p i).eval (s + A.card))^2) ?_
  intro i
  obtain ⟨he,hf,hdeg⟩ := hp i
  exact (((squares_left he).mul (squares_right hf)).mul
    (Squares.single ((Low.card s).eval (p i)))).mono (by omega)

end ChebyshevSelector
