import Ordered
noncomputable section
namespace LieMemory
open Module
variable {ι E : Type} [AddCommGroup E] [Module ℂ E]

def weight (Z : End ℂ E) (v : E) (r : ℝ) : Prop := Z v = (r : ℂ) • v

def frequency (Z : End ℂ E) (A : ι → End ℂ E) (ω : ι → ℝ) : Prop :=
  ∀ i, Z * A i - A i * Z = (ω i : ℂ) • A i

theorem move_weight {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ} {v : E} {r : ℝ}
    (fr : frequency Z A ω) (hi : weight Z v r) (i : ι) :
    weight Z (A i v) (r + ω i) := by
  have e := LinearMap.congr_fun (fr i) v
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.smul_apply,
    show Z v = (r : ℂ) • v from hi,map_smul] at e
  unfold weight
  rw [Complex.ofReal_add,add_smul,add_comm]
  exact sub_eq_iff_eq_add.mp e

def spectralBounds (Z : End ℂ E) (lo hi : ℝ) : Prop :=
  ∀ w : E, w ≠ 0 → ∀ r : ℝ, weight Z w r → lo ≤ r ∧ r ≤ hi

theorem upper_scalar {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ} {v : E} {hi lo : ℝ}
    (fr : frequency Z A ω) (bd : spectralBounds Z lo hi) (top : weight Z v hi)
    (joint : ∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v)
    (i : ι) (up : 0 ≤ ω i) : ∃ z : ℂ, A i v = z • v := by
  rcases up.eq_or_lt with h|h
  · exact joint i h.symm
  refine ⟨0,?_⟩
  rw [zero_smul]
  by_contra hn
  have le := (bd _ hn _ (move_weight fr top i)).2
  linarith

theorem drop_weight {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ} {v : E} {hi δ : ℝ}
    (fr : frequency Z A ω) (top : weight Z v hi)
    (gap : ∀ i, ω i < 0 → ω i ≤ -δ)
    (l : List ι) (neg : ∀ i ∈ l, ω i < 0) :
    ∃ r, weight Z (operatorWord A l v) r ∧ r ≤ hi - l.length * δ := by
  induction l with
  | nil => exact ⟨hi,top,by simp⟩
  | cons i l ih =>
    obtain ⟨r,hr,le⟩ := ih (fun j hj => neg j (List.mem_cons_of_mem _ hj))
    refine ⟨r + ω i,move_weight fr hr i,?_⟩
    rw [List.length_cons,Nat.cast_succ,add_mul]
    linarith [gap i (neg i List.mem_cons_self)]

theorem length_bound {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ}
    {v : E} {hi lo δ : ℝ} {N : ℕ}
    (fr : frequency Z A ω) (bd : spectralBounds Z lo hi) (top : weight Z v hi)
    (pos : 0 < δ) (gap : ∀ i, ω i < 0 → ω i ≤ -δ)
    (width : hi - lo ≤ N * δ) (l : List ι) (neg : ∀ i ∈ l, ω i < 0)
    (hn : operatorWord A l v ≠ 0) : l.length ≤ N := by
  obtain ⟨r,hr,le⟩ := drop_weight fr top gap l neg
  have h : (l.length : ℝ) * δ ≤ N * δ := by linarith [(bd _ hn r hr).1]
  exact_mod_cast (le_of_mul_le_mul_right h pos)

variable [LinearOrder ι]

def boundedWords (ω : ι → ℝ) (N : ℕ) :=
  {l : List ι // l.Pairwise (· ≤ ·) ∧ (∀ i ∈ l, ω i < 0) ∧ l.length ≤ N}

def multiplicities (ω : ι → ℝ) (N : ℕ) (l : boundedWords ω N)
    (i : {j // ω j < 0}) : Fin (N+1) :=
  ⟨l.val.count i.val,Nat.lt_succ_of_le (List.count_le_length.trans l.property.2.2)⟩

theorem multiplicities_injective (ω : ι → ℝ) (N : ℕ) :
    Function.Injective (multiplicities ω N) := by
  intro l r eq
  apply Subtype.ext
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) l.property.1 r.property.1 ?_
  apply List.perm_iff_count.mpr
  intro i
  by_cases h : ω i < 0
  · exact congrArg Fin.val (congrFun eq ⟨i,h⟩)
  rw [List.count_eq_zero_of_not_mem (fun m => h (l.property.2.1 i m)),
    List.count_eq_zero_of_not_mem (fun m => h (r.property.2.1 i m))]

def cyclic (A : ι → End ℂ E) (v : E) :=
  Submodule.span ℂ (Set.range fun l : List ι => operatorWord A l v)

theorem cyclic_span {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ}
    {v : E} {hi lo δ : ℝ} {N : ℕ}
    (cl : bracketSpan A) (mono : Monotone ω) (fr : frequency Z A ω)
    (bd : spectralBounds Z lo hi) (top : weight Z v hi)
    (joint : ∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v)
    (pos : 0 < δ) (gap : ∀ i, ω i < 0 → ω i ≤ -δ)
    (width : hi - lo ≤ N * δ) :
    cyclic A v ≤ Submodule.span ℂ
      (Set.range fun l : boundedWords ω N => operatorWord A l.val v) := by
  let S := Submodule.span ℂ (Set.range fun l : boundedWords ω N => operatorWord A l.val v)
  have lower (l : List ι) (hs : l.Pairwise (· ≤ ·)) (neg : ∀ i ∈ l, ω i < 0) :
      operatorWord A l v ∈ S := by
    by_cases hn : operatorWord A l v = 0
    · rw [hn]; exact S.zero_mem
    exact Submodule.subset_span ⟨⟨l,hs,neg,length_bound fr bd top pos gap width l neg hn⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  apply order_words A cl v S _ l
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact lower [] hw (by simp)
  | append_singleton w i ih =>
    have hp := List.pairwise_append.mp hw
    rcases lt_or_ge (ω i) 0 with hi|hi
    · apply lower _ hw
      intro j hj
      rcases List.mem_append.mp hj with m|m
      · exact (mono (hp.2.2 j m i (by simp))).trans_lt hi
      · rwa [List.mem_singleton.mp m]
    obtain ⟨z,e⟩ := upper_scalar fr bd top joint i hi
    rw [word_append,operatorWord,operatorWord,mul_one,mul_apply_eq_comp,e,map_smul]
    exact S.smul_mem z (ih hp.1)

omit [LinearOrder ι] in
theorem cyclic_top {A : ι → End ℂ E} {v : E} (hv : v ≠ 0)
    (irr : ∀ U : Submodule ℂ E, (∀ i, ∀ x ∈ U, A i x ∈ U) → U = ⊥ ∨ U = ⊤) :
    cyclic A v = ⊤ := by
  have mem (l : List ι) : operatorWord A l v ∈ cyclic A v :=
    Submodule.subset_span ⟨l,rfl⟩
  have stable (i : ι) : ∀ x ∈ cyclic A v, A i x ∈ cyclic A v := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨l,rfl⟩ := h
      exact mem (i::l)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  refine (irr _ stable).resolve_left ?_
  intro he
  have hm : v ∈ cyclic A v := mem []
  rw [he,Submodule.mem_bot] at hm
  exact hv hm

variable [Fintype ι]

theorem cyclic_dimension {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ}
    {v : E} {hi lo δ : ℝ} {N : ℕ}
    (cl : bracketSpan A) (mono : Monotone ω) (fr : frequency Z A ω)
    (bd : spectralBounds Z lo hi) (top : weight Z v hi)
    (joint : ∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v)
    (pos : 0 < δ) (gap : ∀ i, ω i < 0 → ω i ≤ -δ)
    (width : hi - lo ≤ N * δ) :
    finrank ℂ (cyclic A v) ≤ (N+1) ^ Fintype.card {i // ω i < 0} := by
  let f := multiplicities ω N
  have inj := multiplicities_injective ω N
  let _ : Fintype (boundedWords ω N) := Fintype.ofInjective f inj
  let g : boundedWords ω N → E := fun l => operatorWord A l.val v
  have inc := cyclic_span cl mono fr bd top joint pos gap width
  let _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  refine (Submodule.finrank_mono inc).trans ((finrank_range_le_card g).trans ?_)
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj

omit [LinearOrder ι] in
theorem negative_gap (ω : ι → ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, ω i < 0 → ω i ≤ -δ := by
  classical
  suffices h : ∀ s : Finset ι, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, ω i < 0 → ω i ≤ -δ by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨δ,hδ,b⟩ := ih
    by_cases hn : ω i < 0
    · refine ⟨min δ (-ω i),lt_min hδ (neg_pos.mpr hn),?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with rfl|mem
      · simpa only [neg_neg] using neg_le_neg (min_le_right δ (-ω j))
      exact (b j mem h).trans (neg_le_neg (min_le_left _ _))
    refine ⟨δ,hδ,?_⟩
    intro j hj h
    rcases Finset.mem_insert.mp hj with rfl|mem
    · contradiction
    exact b j mem h

theorem block_dimension (ω : ι → ℝ) (mono : Monotone ω) (W : ℝ) :
    ∃ t : ℕ, 0 < t ∧ ∀ (m : ℕ) (B : Type) [AddCommGroup B] [Module ℂ B]
      (Z : End ℂ B) (A : ι → End ℂ B) (v : B) (lo hi : ℝ),
      bracketSpan A → frequency Z A ω → spectralBounds Z lo hi →
      hi - lo ≤ m * W → v ≠ 0 → weight Z v hi →
      (∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v) →
      (∀ U : Submodule ℂ B, (∀ i, ∀ x ∈ U, A i x ∈ U) → U = ⊥ ∨ U = ⊤) →
      finrank ℂ B ≤ (t * (m+1)) ^ Fintype.card {i // ω i < 0} := by
  obtain ⟨δ,pos,gap⟩ := negative_gap ω
  obtain ⟨k,hk⟩ := exists_nat_gt (W / δ)
  have hW := (div_lt_iff₀ pos).mp hk
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro m B _ _ Z A v lo hi cl fr bd wd hv top joint irr
  have width : hi - lo ≤ ((m*k : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul,mul_assoc]
    exact wd.trans (mul_le_mul_of_nonneg_left hW.le (Nat.cast_nonneg _))
  have bound := cyclic_dimension cl mono fr bd top joint pos gap width
  rw [cyclic_top hv irr,finrank_top] at bound
  refine bound.trans (Nat.pow_le_pow_left ?_ _)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm k m]
  omega

omit [Fintype ι] [LinearOrder ι] in
theorem joint_line [FiniteDimensional ℂ E] (A : ι → End ℂ E)
    (s : Finset ι) (P : Submodule ℂ E) (hp : P ≠ ⊥)
    (stable : ∀ i ∈ s, ∀ x ∈ P, A i x ∈ P)
    (com : ∀ i ∈ s, ∀ j ∈ s, Commute (A i) (A j)) :
    ∃ v ∈ P, v ≠ 0 ∧ ∀ i ∈ s, ∃ z : ℂ, A i v = z • v := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨v,hv,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    exact ⟨v,hv,h,by simp⟩
  | @insert i s _ ih =>
    let _ : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hp
    let T : End ℂ P := (A i).restrict (stable i (Finset.mem_insert_self _ _))
    obtain ⟨z,hz⟩ := T.exists_eigenvalue
    obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
    let Q := P ⊓ (A i).eigenspace z
    have hq : Q ≠ ⊥ := by
      apply (Submodule.ne_bot_iff (p := Q)).mpr
      refine ⟨w,⟨w.property,Module.End.mem_eigenspace_iff.mpr ?_⟩,?_⟩
      · exact congrArg Subtype.val hw.apply_eq_smul
      · exact fun e => hw.2 (Subtype.ext e)
    have inc : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have keep (j : ι) (hj : j ∈ s) (x : E) (hx : x ∈ Q) : A j x ∈ Q := by
      refine ⟨stable j (inc j hj) x hx.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      have eq := LinearMap.congr_fun (com i (Finset.mem_insert_self _ _) j (inc j hj)).eq x
      rw [mul_apply_eq_comp,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp hx.2,map_smul] at eq
      exact eq
    obtain ⟨v,hv,hne,h⟩ := ih Q hq keep (fun j hj k hk => com j (inc j hj) k (inc k hk))
    refine ⟨v,hv.1,hne,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact ⟨z,Module.End.mem_eigenspace_iff.mp hv.2⟩
    exact h j mem

omit [LinearOrder ι] in
theorem highest_line [FiniteDimensional ℂ E] {Z : End ℂ E} {A : ι → End ℂ E}
    {ω : ι → ℝ} {hi : ℝ} (fr : frequency Z A ω) (top : Z.HasEigenvalue (hi : ℂ))
    (com : ∀ i, ω i = 0 → ∀ j, ω j = 0 → Commute (A i) (A j)) :
    ∃ v : E, v ≠ 0 ∧ weight Z v hi ∧ ∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v := by
  let P := Z.eigenspace (hi : ℂ)
  let s := Finset.univ.filter (fun i => ω i = 0)
  have mem : ∀ i, i ∈ s ↔ ω i = 0 := by simp [s]
  have stable (i : ι) (h : i ∈ s) (x : E) (hx : x ∈ P) : A i x ∈ P := by
    have e := move_weight fr (v := x) (r := hi) (Module.End.mem_eigenspace_iff.mp hx) i
    rw [(mem i).mp h,add_zero] at e
    exact Module.End.mem_eigenspace_iff.mpr e
  obtain ⟨v,hv,hn,h⟩ := joint_line A s P top stable
    (fun i hi j hj => com i ((mem i).mp hi) j ((mem j).mp hj))
  exact ⟨v,hn,Module.End.mem_eigenspace_iff.mp hv,fun i hi => h i ((mem i).mpr hi)⟩

theorem uniform_dimension (ω : ι → ℝ) (mono : Monotone ω) (W : ℝ) :
    ∃ t : ℕ, 0 < t ∧ ∀ (m : ℕ) (B : Type) [AddCommGroup B] [Module ℂ B]
      [FiniteDimensional ℂ B] (Z : End ℂ B) (A : ι → End ℂ B) (lo hi : ℝ),
      bracketSpan A → frequency Z A ω → spectralBounds Z lo hi →
      hi - lo ≤ m * W → Z.HasEigenvalue (hi : ℂ) →
      (∀ i, ω i = 0 → ∀ j, ω j = 0 → Commute (A i) (A j)) →
      (∀ U : Submodule ℂ B, (∀ i, ∀ x ∈ U, A i x ∈ U) → U = ⊥ ∨ U = ⊤) →
      finrank ℂ B ≤ t ^ Fintype.card {i // ω i < 0} * (m+1) ^ Fintype.card {i // ω i < 0} := by
  obtain ⟨t,ht,b⟩ := block_dimension ω mono W
  refine ⟨t,ht,?_⟩
  intro m B _ _ _ Z A lo hi cl fr bd wd top com irr
  obtain ⟨v,hv,e,joint⟩ := highest_line fr top com
  rw [← Nat.mul_pow]
  exact b m B Z A v lo hi cl fr bd wd hv e joint irr

end LieMemory
