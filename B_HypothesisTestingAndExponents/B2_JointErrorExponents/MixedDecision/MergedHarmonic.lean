import MergedColumns

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A B : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def joinedGram (V : Matrix H A ℂ) (U : Matrix H B ℂ) :=
  (joinedColumns V U)ᴴ * joinedColumns V U

def joinedDeviation (V : Matrix H A ℂ) (U : Matrix H B ℂ) := deviation (joinedGram V U)

theorem harmonic_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonic x y ≤ x ∧ harmonic x y ≤ y := by
  unfold harmonic
  constructor <;> rw [div_le_iff₀ (by positivity : 0 < x+y)] <;> nlinarith

omit [DecidableEq H] in
theorem column_subset_deviation (V : Matrix H A ℂ) (W : Matrix H B ℂ) (j : A → B)
    (hi : Function.Injective j) (he : ∀ i a, V i a = W i (j a)) :
    deviation (Vᴴ * V) ≤ deviation (Wᴴ * W) := by
  have h (a b) : cross (Vᴴ * V) a b = cross (Wᴴ * W) (j a) (j b) := by
    simp only [cross,Matrix.sub_apply,Matrix.one_apply,hi.eq_iff,
      Matrix.mul_apply,conjTranspose_apply,he]
  let f := fun p : B × B => cross (Wᴴ * W) p.1 p.2 ^ 2
  let k := Prod.map j j
  have hk : Function.Injective k := Function.Injective.prodMap hi hi
  unfold deviation
  apply Real.sqrt_le_sqrt
  simp only [h]
  change ∑ p : A × A, f (k p) ≤ ∑ p, f p
  rw [← Finset.sum_image hk.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => sq_nonneg _)

omit [DecidableEq H] in
theorem single_deviation (V : Matrix H A ℂ) (U : Matrix H B ℂ) :
    deviation (Vᴴ * V) ≤ joinedDeviation V U :=
  column_subset_deviation V (joinedColumns V U) Sum.inl Sum.inl_injective (fun _ _ => rfl)

omit [Fintype I] [DecidableEq H] in
theorem selected_deviation (V : Matrix H A ℂ) (U : Matrix H B ℂ) (g : A → I)
    (z : Edge I) :
    joinedDeviation (restrictedColumns V g z) U ≤ joinedDeviation V U := by
  let j : Selected g z ⊕ B → A ⊕ B := Sum.map Subtype.val id
  have hj : Function.Injective j := by
    rintro (x|x) (y|y) h <;> simp_all [j,Subtype.val_inj]
  exact column_subset_deviation _ (joinedColumns V U) j hj (by rintro i (x|y) <;> rfl)

omit [DecidableEq H] in
theorem joined_harmonic (V : Matrix H A ℂ) (U : Matrix H B ℂ)
    {v : A → ℝ} {u : B → ℝ} {R : ℝ} (hv : ∀ x, 0 < v x) (hu : ∀ k, 0 < u k)
    (hr : 0 ≤ R) (hr' : ∀ k, u k ≤ R) :
    gramSum (joinedGram V U) (Sum.elim v u) ≤ gramSum (Vᴴ * V) v +
      R * (joinedDeviation V U)^2 / 2 := by
  let G := joinedGram V U
  let L : A ⊕ B → A ⊕ B → ℝ :=
    Sum.elim (fun x => Sum.elim (gramTerm (Vᴴ * V) v x) (fun _ => 0)) (fun _ _ => 0)
  have h (p : (A ⊕ B) × (A ⊕ B)) :
      gramTerm G (Sum.elim v u) p.1 p.2 ≤ L p.1 p.2 + R * cross G p.1 p.2 ^ 2 := by
    rcases p with ⟨x|k,y|l⟩
    · have he : cross G (.inl x) (.inl y) = cross (Vᴴ * V) x y := by
        simp [cross,G,joinedGram,joinedColumns,Matrix.one_apply,Matrix.mul_apply]
      simp only [L,gramTerm,Sum.elim_inl,he]
      exact le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _))
    · simp only [L,gramTerm,Sum.elim_inl,Sum.elim_inr,zero_add]
      exact mul_le_mul_of_nonneg_right ((harmonic_upper (hv x) (hu l)).2.trans (hr' l))
        (sq_nonneg _)
    · simp only [L,gramTerm,Sum.elim_inl,Sum.elim_inr,zero_add]
      exact mul_le_mul_of_nonneg_right ((harmonic_upper (hu k) (hv y)).1.trans (hr' k))
        (sq_nonneg _)
    · simp only [L,gramTerm,Sum.elim_inr,zero_add]
      exact mul_le_mul_of_nonneg_right ((harmonic_upper (hu k) (hu l)).1.trans (hr' k))
        (sq_nonneg _)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun p _ => h p)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hl : (∑ p : (A ⊕ B) × (A ⊕ B), L p.1 p.2) =
      ∑ p : A × A, gramTerm (Vᴴ * V) v p.1 p.2 := by
    simp [L,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rw [hl] at ht
  rw [gramSum,gramSum,joinedDeviation,deviation,Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),← add_div]
  exact div_le_div_of_nonneg_right ht (by norm_num)

omit [DecidableEq H] in
theorem joined_size (V : Matrix H A ℂ) (U : Matrix H B ℂ) {s : ℝ}
    (h : ∀ x y, cross (joinedGram V U) x y ^ 2 ≤ s) :
    (joinedDeviation V U)^2 ≤ ((Fintype.card A : ℝ) + Fintype.card B)^2 * s := by
  rw [joinedDeviation,deviation,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun (p : (A ⊕ B) × (A ⊕ B)) _ =>
    h p.1 p.2)).trans ?_
  simp [Fintype.card_sum,Fintype.card_prod,pow_two]


omit [LinearOrder I] [DecidableEq B] in
theorem monotone_loss (M : Test I H) (f : B → I) {U : Matrix H B ℂ}
    (hu : ∀ k, ((Uᴴ * U) k k).re = 1) {a b : B → ℝ} (h : ∀ k, a k ≤ b k) :
    columnLoss M U f a ≤ columnLoss M U f b := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) ?_
  have hk := (Complex.nonneg_iff.mp
    (((M.effect (f k)).2.conjTranspose_mul_mul_same U).diag_nonneg (i := k))).1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re,
    hu k] at hk
  exact hk

theorem padded_bounds [Nonempty I] (e : B → Edge I) {g : A → I} {V : Matrix H A ℂ}
    {U : Matrix H B ℂ} {v : A → ℝ} {u a b : B → ℝ} {d R : ℝ}
    (hg : grouped (Vᴴ * V) g) (hv : ∀ x, 0 < v x) (hu : ∀ k, ((Uᴴ * U) k k).re = 1)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hp : ∀ k, 0 < u k) (hs : ∀ k, max (a k) (b k) ≤ u k)
    (hr : 0 ≤ R) (hr' : ∀ k, u k ≤ R) (hδ : joinedDeviation V U ≤ d) (hd : d < 1/4) :
    (∀ M : Test I H, commonFloor a b + (1-d) * gramSum (Vᴴ * V) v ≤
      combinedLoss M V g v U e a b) ∧
    (∃ M : Test I H, combinedLoss M V g v U e a b ≤ commonFloor a b +
      (1+16*d) * (gramSum (Vᴴ * V) v + R*d^2/2)) := by
  have h (M : Test I H) := combined_bounds M V g v e hu ha hb
  have hi (x) : ((Vᴴ * V) x x).re = 1 := by rw [hg x x rfl]; simp
  have hw : ∀ c, 0 < Sum.elim v u c := by
    rintro (x|k)
    · exact hv x
    · exact hp k
  have ht : 0 ≤ gramSum (Vᴴ * V) v :=
    div_nonneg (Finset.sum_nonneg fun _ _ => gram_term_nonneg hv _ _ _) (by norm_num)
  constructor
  · intro N
    refine le_trans ?_ (h N).1
    exact add_le_add_right ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((single_deviation V U).trans hδ) _) ht).trans
        (povm_gram_lower N V hg hv).2.2.1) _
  obtain ⟨M,_,hm⟩ := povm_gram_upper (mergedLabel g e a b) _
    (joined_diagonal hi hu) hw (hδ.trans_lt hd)
  have hk : ∀ c, mergedWeight v a b c ≤ Sum.elim v u c := by
    rintro (x|k)
    · exact le_rfl
    · exact hs k
  refine ⟨M,(h M).2.trans (add_le_add_right (((monotone_loss M _
    (joined_diagonal hi hu) hk).trans hm).trans ?_) _)⟩
  have h0 : 0 ≤ joinedDeviation V U := Real.sqrt_nonneg _
  have hd0 := h0.trans hδ
  have hl : gramSum (joinedGram V U) (Sum.elim v u) ≤ gramSum (Vᴴ * V) v + R*d^2/2 := by
    refine (joined_harmonic V U hv hp hr hr').trans (add_le_add_right ?_ _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hδ 2) hr) (by norm_num)
  exact mul_le_mul (show 1+16*joinedDeviation V U ≤ 1+16*d by linarith) hl
    (div_nonneg (Finset.sum_nonneg fun _ _ => gram_term_nonneg hw _ _ _) (by norm_num))
    (by positivity)

end MultipleDecisions
