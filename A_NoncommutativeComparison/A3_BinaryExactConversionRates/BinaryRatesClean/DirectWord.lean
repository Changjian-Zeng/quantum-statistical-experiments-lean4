import TraceList

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000

variable {L : Type} [Fintype L] {g : Packet L → ℝ} {v : L → ℝ} {X Z : Packet L}

theorem direct_entry (r : Ordinary v g) (f : X.D → Z.D) (hf : Function.Injective f)
    (keep : ∀ j x y, Z.val j (f x) (f y) = X.val j x y)
    (miss : ∀ j z y, z ∉ Set.range f → Z.val j z (f y) = 0)
    (x y : X.D) : matrixOf r Z (f x) (f y) = matrixOf r X x y := by
  let E : Matrix Z.D X.D ℂ := (1 : Sq Z.D).submatrix id f
  have first (A : Sq Z.D) (z : Z.D) (b : X.D) : (A * E) z b = A z (f b) := by
    simp [E, Matrix.mul_apply, Matrix.one_apply, mul_ite]
  have second (B : Sq X.D) (a b : X.D) : (E * B) (f a) b = B a b := by
    simp [E, Matrix.mul_apply, Matrix.one_apply, ite_mul, hf.eq_iff]
  have link : Links Z X E := by
    intro j
    ext z b : 1
    rw [first]
    by_cases m : z ∈ Set.range f
    · obtain ⟨a,rfl⟩ := m
      rw [second, keep]
    · have ne (a : X.D) : z ≠ f a := fun e => m ⟨a,e.symm⟩
      rw [miss j z b m]
      simp [E, Matrix.mul_apply, ne]
  rw [← first (matrixOf r Z) (f x) y, (represents r Z).natural (represents r X) link, second]

theorem direct_word (r : Ordinary v g) (f : X.D → Z.D) (hf : Function.Injective f)
    (keep : ∀ j x y, Z.val j (f x) (f y) = X.val j x y)
    (miss : ∀ j z y, z ∉ Set.range f → Z.val j z (f y) = 0)
    {α : Type} [Fintype α] [DecidableEq α] (x y : α → X.D) :
    matrixOf r (words Z α) (f ∘ x) (f ∘ y) = matrixOf r (words X α) x y := by
  let F : (words X α).D → (words Z α).D := fun u => f ∘ u
  apply direct_entry (X := words X α) (Z := words Z α) r F _ _ _ x y
  · intro u v e
    exact funext fun i => hf (congrFun e i)
  · intro j u v
    change (∏ i, Z.val j (f (u i)) (f (v i))) = ∏ i, X.val j (u i) (v i)
    simp only [keep]
  · intro j z b m
    have off : ∃ i, z i ∉ Set.range f := by
      by_contra! h
      apply m
      choose u hu using h
      exact ⟨u, funext hu⟩
    obtain ⟨i,hi⟩ := off
    change (∏ k, Z.val j (z k) (f (b k))) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (miss j _ _ hi)

theorem direct_left (r : Ordinary v g) (X Y : Packet L)
    {α : Type} [Fintype α] [DecidableEq α] (x y : α → X.D) :
    matrixOf r (words (X.sum Y) α) (Sum.inl ∘ x) (Sum.inl ∘ y) =
      matrixOf r (words X α) x y := by
  refine direct_word (X := X) (Z := X.sum Y) r Sum.inl Sum.inl_injective
    (fun _ _ _ => rfl) ?_ x y
  rintro j (z|z) b m
  · exact (m ⟨z,rfl⟩).elim
  · rfl

theorem direct_right (r : Ordinary v g) (X Y : Packet L)
    {α : Type} [Fintype α] [DecidableEq α] (x y : α → Y.D) :
    matrixOf r (words (X.sum Y) α) (Sum.inr ∘ x) (Sum.inr ∘ y) =
      matrixOf r (words Y α) x y := by
  refine direct_word (X := Y) (Z := X.sum Y) r Sum.inr Sum.inr_injective
    (fun _ _ _ => rfl) ?_ x y
  rintro j (z|z) b m
  · rfl
  · exact (m ⟨z,rfl⟩).elim

end TraceStates

#print axioms TraceStates.direct_entry
#print axioms TraceStates.direct_word
#print axioms TraceStates.direct_left
#print axioms TraceStates.direct_right
