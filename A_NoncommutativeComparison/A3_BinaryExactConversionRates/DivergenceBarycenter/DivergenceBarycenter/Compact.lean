import DivergenceBarycenter.Model

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {X : Type*} {S : System X} {P : Set (X → ℝ)}

theorem closed_law {g : X → ℝ} (hg : g ∈ spectrum S P)
    {a b : (X → ℝ) → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ f ∈ P, a (normalize S f) ≤ b (normalize S f)) : a g ≤ b g :=
  closure_minimal (s := normalize S '' P) (t := {k | a k ≤ b k})
    (by rintro _ ⟨f,hf,rfl⟩; exact h f hf) (isClosed_le ha hb) hg

theorem closed_identity {g : X → ℝ} (hg : g ∈ spectrum S P)
    {a b : (X → ℝ) → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ f ∈ P, a (normalize S f) = b (normalize S f)) : a g = b g :=
  closure_minimal (s := normalize S '' P) (t := {k | a k = b k})
    (by rintro _ ⟨f,hf,rfl⟩; exact h f hf) (isClosed_eq ha hb) hg

theorem Tests.laws (t : Tests S P) (k : spectrum S P) :
    Divergence S k.val ∧ k.val S.ref = 1 := by
  have e := fun f hf => (t.divergence hf).normed (t.pos f hf)
  constructor
  · refine ⟨⟨?_, fun x y => ?_, fun x n => ?_⟩, fun x y h => ?_⟩
    · exact closed_identity k.property (continuous_apply _) continuous_const fun f h => (e f h).unit
    · exact closed_identity k.property (continuous_apply _)
        ((continuous_apply x).add (continuous_apply y)) fun f h => (e f h).prod x y
    · exact closed_identity k.property (continuous_apply _)
        (continuous_const.mul (continuous_apply x)) fun f h => (e f h).pow x n
    · exact closed_law k.property (continuous_apply y) (continuous_apply x)
        fun f hf => (e f hf).mono x y h
  · exact closed_identity k.property (continuous_apply _) continuous_const
      fun f h => div_self (t.pos f h).ne'

theorem Tests.compact (t : Tests S P) : IsCompact (spectrum S P) := by
  choose n hn using S.prepare
  apply (isCompact_Icc (a := (0 : X → ℝ)) (b := fun x => (n x : ℝ))).of_isClosed_subset
    isClosed_closure
  intro k hk
  obtain ⟨d, h⟩ := t.laws ⟨k,hk⟩
  refine ⟨d.nonneg, fun x => ?_⟩
  have e := d.mono _ _ (hn x)
  rw [d.pow,h,mul_one] at e
  exact e

theorem Tests.hausdorff (_t : Tests S P) : T2Space (spectrum S P) := inferInstance

def coord {K : Set (X → ℝ)} (x : X) : C(K, ℝ) :=
  ⟨fun k => k.val x, (continuous_apply x).comp continuous_subtype_val⟩

theorem real_gap {x y : ℝ} (h : x < y) :
    ∃ n a b : ℕ, 0 < n ∧ n*x < (a:ℝ)-b ∧ (a:ℝ)-b < n*y := by
  obtain ⟨q,hx,hy⟩ := exists_rat_btwn h
  refine ⟨q.den,q.num.toNat,(-q.num).toNat,q.den_pos,?_⟩
  have e : (q.num.toNat : ℝ) - (-q.num).toNat = q.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [e,mul_comm _ x,mul_comm _ y]
  rw [Rat.cast_def] at hx hy
  exact ⟨(lt_div_iff₀ hd).mp hx,(div_lt_iff₀ hd).mp hy⟩

end DivergenceBarycenter
