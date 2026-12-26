import QuantumCommon.AdaptiveCombine

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

set_option maxHeartbeats 1200000 in
theorem adaptive_main (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hy : ∑ j, vecProj (y j) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (M : I → Matrix F F ℂ) (hm : ∀ l, (M l).PosSemidef) (hs : ∑ l, M l = 1)
    (W : Fin d → Fin d → Prop) [DecidableRel W] (D : Matrix (Fin d) (Fin d) ℂ)
    (hD : ∀ i j, D i j = star (x i) ⬝ᵥ y j)
    (mass : (∑ i, ∑ j, if W i j then ‖D i j‖^2 else 0) ≤ (1/32:ℝ)^2) :
    ∃ A B r : Fin d → Fin d → I → ℝ,
      (∀ i j, W i j → (∀ l, 0 ≤ A i j l) ∧ (∀ l, 0 ≤ B i j l) ∧
        (∀ l, A i j l * B i j l = (r i j l)^2) ∧ (∀ l, 0 ≤ r i j l) ∧
        (∑ l, r i j l) = ‖D i j‖) ∧
      ∀ u, 0 ≤ u → (∑ i, ∑ j, if W i j then
        cappedRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) ‖D i j‖
          (p i) (q j) (A i j) (B i j) (r i j) u else 0) ≤
          68*d*readoutRisk (testRow M P) (testRow M Q) u := by
  let a := testRow M P
  let b := testRow M Q
  let c i j l := star (x i) ⬝ᵥ (M l *ᵥ y j)
  have ha : ∀ l, 0 ≤ a l := fun l => adaptive_point_nonneg x p hP hp (hm l)
  have hb : ∀ l, 0 ≤ b l := fun l => adaptive_point_nonneg y q hQ hq (hm l)
  have hz (i j : Fin d) (h : p i*q j ≠ 0) (l : I) (he : a l*b l = 0) : c i j l = 0 :=
    adaptive_point_zero x y p q hP hQ hp hq (hm l) i j
      (lt_of_le_of_ne (mul_nonneg (hp i) (hq j)) (Ne.symm h)) he
  have hc (i j : Fin d) : (∑ l, c i j l) = D i j :=
    (adaptive_overlap M hs (x i) (y j)).trans (hD i j).symm
  choose A B r hA hB he hr ht hcol hcut using
    fun i j => adaptive_tables a b (c i j) (p i) (q j) ha hb (hp i) (hq j) (hz i j)
  have hw (i j : Fin d) : ∑ l, r i j l = ‖D i j‖ := (ht i j).trans (congrArg _ (hc i j))
  refine ⟨A,B,r,fun i j _ => ⟨hA i j,hB i j,he i j,hr i j,hw i j⟩,?_⟩
  intro u hu
  let Z := strictEffect M P Q u
  obtain ⟨hl,hv,_,_,_⟩ := adaptive_balance W D mass
  have h₁ := adaptive_columns x y p q hP hQ hp hq M hm A B r u hu hcol
  have h₂ := adaptive_tail x y p q hx hy hP hQ hp hq M hm hs u hu
  refine adaptive_combine W _ _ _ _ h₁ h₂ ?_ ?_ ?_
  · intro i j _
    have hn := Nat.zero_lt_of_lt i.isLt
    have hxy : D i j - star (x i) ⬝ᵥ (Z *ᵥ y j) =
        star (x i) ⬝ᵥ ((1-Z) *ᵥ y j) := by
      rw [hD, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    obtain ⟨h3,h4⟩ := adaptive_overlap_cut M hs P Q (x i) (y j) u
    refine adaptive_pair_cap a b (A i j) (B i j) (r i j) (D i j) _ _
      (hp i) (hq j) hu (by positivity) (hl i j) (hv i j) (hr i j) (hw i j) hxy ?_ ?_
    · intro h h'
      have hi := (hcut i j h u hu).1 h'
      rw [hc] at hi
      simpa only [c,a,b,h3,Z] using hi
    · intro h h'
      have hi := (hcut i j h u hu).2 h'
      rw [hc] at hi
      simpa only [c,a,b,h4,Z] using hi
  · intro i j
    refine Finset.sum_nonneg fun l _ => ?_
    split
    · exact le_rfl
    · split
      · exact mul_nonneg (mul_nonneg hu (hq j)) (hB i j l)
      · exact mul_nonneg (hp i) (hA i j l)
  · intro i j
    exact add_nonneg (mul_nonneg (mul_nonneg hu (hq j)) (sq_nonneg _))
      (mul_nonneg (hp i) (sq_nonneg _))

end QuantumCommon
