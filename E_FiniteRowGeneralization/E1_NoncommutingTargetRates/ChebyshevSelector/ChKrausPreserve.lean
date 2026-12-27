import ChKrausEval

namespace ChebyshevSelector
open Matrix Finset BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ}

scoped notation "RestMode" =>
  (fun {D J : Type} [Fintype D] [DecidableEq D] [DecidableEq J]
      (P : Matrix J J ℂ) (S : Finset D) =>
    OccupTensor (fun j : D => ite (j ∈ S) (1 : Matrix J J ℂ) P))

theorem rest_mode_mul (P : Matrix J J ℂ) (S : Finset D) :
    OccupQ P S * RestMode P S = Occup P S := by
  dsimp only
  rw [occup_tensor_mul]
  congr 1
  funext j
  by_cases h : j ∈ S <;> simp [h]

theorem rest_kraus (S : Finset D) {K : Matrix (D → J) (D → J) ℂ}
    (h : K * OccupQ P S = K) :
    K * RestMode P S = K * Occup P S := by
  rw [← rest_mode_mul,← Matrix.mul_assoc,h]

theorem span_commutes {d : ℕ} {K E : Matrix (D → J) (D → J) ℂ}
    (hk : K ∈ OccupSpan D P d) (h : ∀ A : Finset D, Commute (OccupQ P A) E) :
    Commute K E := by
  refine Submodule.span_induction (R := ℂ) (p := fun M _ => Commute M E)
    ?_ (Commute.zero_left _) (fun _ _ _ _ hx hy => Commute.add_left hx hy)
    (fun r _ _ hx => Commute.smul_left hx r) hk
  rintro _ ⟨S,_,rfl⟩
  exact h S

theorem occup_commute {d : ℕ} {K : Matrix (D → J) (D → J) ℂ}
    (hk : K ∈ OccupSpan D P d) (B : D → Matrix J J ℂ)
    (hb : ∀ j, Commute P (B j)) : Commute K (OccupTensor B) := by
  refine span_commutes hk (fun S => ?_)
  show OccupQ P S * OccupTensor B = OccupTensor B * OccupQ P S
  dsimp only
  rw [occup_tensor_mul,occup_tensor_mul]
  congr 1
  funext j
  by_cases h : j ∈ S
  · rw [ite_eq_left h]
    exact ((Commute.one_left _).sub_left (hb j)).eq
  · simp [h]

theorem occup_preserves {d : ℕ} {K : Matrix (D → J) (D → J) ℂ}
    (hk : K ∈ OccupSpan D P d) {V : Matrix J J ℂ} (hv : Commute P V)
    (F : Finset (Finset D)) : Commute K (∑ A ∈ F, Occup V A) := by
  apply Commute.sum_right
  intro A _
  apply occup_commute hk
  intro j
  by_cases h : j ∈ A
  · rw [ite_eq_left h]
    exact (Commute.one_right _).sub_right hv
  · rw [ite_eq_right h]
    exact hv

theorem occup_preserves_range {d : ℕ} {K : Matrix (D → J) (D → J) ℂ}
    (hk : K ∈ OccupSpan D P d) {V : Matrix J J ℂ} (hv : Commute P V)
    (ℓ : ℕ) :
    let E := ∑ A : Finset D with A.card ≤ ℓ, Occup V A
    ∀ x ∈ LinearMap.range E.mulVecLin, K *ᵥ x ∈ LinearMap.range E.mulVecLin := by
  intro E x hx
  obtain ⟨y,rfl⟩ := hx
  refine ⟨K *ᵥ y,?_⟩
  have he : K * E = E * K := (occup_preserves hk hv _).eq
  change E *ᵥ (K *ᵥ y) = K *ᵥ (E *ᵥ y)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]

theorem occup_aux_effect {I : Type} [Fintype I] {d : ℕ}
    {K : I → Matrix (D → J) (D → J) ℂ}
    (hk : ∀ i, K i ∈ OccupSpan D P d)
    {E : Matrix (D → J) (D → J) ℂ}
    (he : ∀ A : Finset D, Commute E (Occup P A))
    (hp : P * P = P) :
    (∑ i, (K i)ᴴ * E * K i) = (∑ i, (K i)ᴴ * K i) * E := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : Commute (K i) E := by
    refine span_commutes (hk i) (fun S => ?_)
    rw [occup_q_span hp]
    exact Commute.sum_left _ _ _ fun A _ => (he A).symm.smul_left _
  rw [Matrix.mul_assoc,← hh.eq,Matrix.mul_assoc]

end ChebyshevSelector
