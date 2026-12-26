import QuantumCommon.Select

/-! Descent and pullback along a map of hypothesis labels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {ι ο τ σ : Type} [Fintype ι] [Fintype ο]

theorem crosses_image (X : τ → Matrix ι ι ℂ) (e : σ → τ) (S T : Set σ) :
    Crosses (fun i => X (e i)) S T ↔ Crosses X (e '' S) (e '' T) := by
  constructor
  · rintro ⟨u,v,hu,hv,hne⟩
    refine ⟨u,v,?_,?_,hne⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact hu i hi
    · rintro _ ⟨i,hi,rfl⟩
      exact hv i hi
  · rintro ⟨u,v,hu,hv,hne⟩
    exact ⟨u,v,fun i hi => hu _ ⟨i,hi,rfl⟩,fun i hi => hv _ ⟨i,hi,rfl⟩,hne⟩

theorem support_tests_pullback {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (h : SupportTests X Y) (e : σ → τ) :
    SupportTests (fun i => X (e i)) (fun i => Y (e i)) :=
  ⟨fun i j => h.1 (e i) (e j), fun i j => h.2.1 (e i) (e j),
   fun S T hc => (crosses_image Y e S T).mpr
     (h.2.2 _ _ ((crosses_image X e S T).mp hc))⟩

variable [DecidableEq ι] [DecidableEq ο]

/-- Equal source rows need only one representative. The channel obtained on
the reduced family already works for every original row. -/
theorem prepared_of_injective_case [Fintype τ]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ht : SupportTests X Y)
    (hcase : ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
       (P : σ → Matrix ι ι ℂ) (Q : σ → Matrix ο ο ℂ),
       (∀ i, IsQuantumState (P i)) → (∀ i, IsQuantumState (Q i)) →
       SupportTests P Q → Function.Injective P → Prepared P Q) : Prepared X Y := by
  classical
  let e : Set.range X → τ := fun t => Classical.choose t.property
  have he (t : Set.range X) : X (e t) = t.val := Classical.choose_spec t.property
  have hinj : Function.Injective (fun t => X (e t)) := by
    intro a b hab
    exact Subtype.ext ((he a).symm.trans (hab.trans (he b)))
  obtain ⟨n,hn,Φ,hΦ⟩ := hcase (fun t => X (e t)) (fun t => Y (e t))
    (fun i => hx _) (fun i => hy _) (support_tests_pullback ht e) hinj
  refine ⟨n,hn,Φ,?_⟩
  intro i
  let t : Set.range X := ⟨X i, i, rfl⟩
  have hxi : X (e t) = X i := he t
  have hi : Φ.apply (tensorPowerMat (X (e t)) n) = Y (e t) := hΦ t
  rw [ht.1 _ _ hxi, hxi] at hi
  exact hi

end QuantumCommon

