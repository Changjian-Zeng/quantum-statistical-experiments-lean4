import ChKrausFirst

namespace ChebyshevSelector
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem unitary_column (g : I → ℝ) (h : (∑ i, (g i)^2 = 1) ∨ ∀ i, g i = 0) :
    ∃ W : Matrix (Unit ⊕ I) (Unit ⊕ I) ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ∀ x : I → ℝ, let t := ∑ i, g i * x i
        W *ᵥ Sum.elim (fun _ => 0) (fun i => (x i:ℂ)) =
          Sum.elim (fun _ => (t:ℂ)) (fun i => ((x i - g i*t : ℝ):ℂ)) := by
  rcases h with h | h
  case inr => exact ⟨1,by simp,by simp,fun x => by simp [h]⟩
  let G : Matrix I Unit ℂ := Matrix.of fun i _ => (g i:ℂ)
  have he : Gᴴ * G = 1 := by
    ext i j
    have h' := congrArg (fun x : ℝ => (x:ℂ)) h
    simpa [G,Matrix.mul_apply,pow_two] using h'
  let R := 1 - G * Gᴴ
  have hr : Rᴴ = R := by simp [R]
  have hx : Gᴴ * R = 0 := by unfold R; rw [Matrix.mul_sub,← Matrix.mul_assoc,he]; simp
  have hy : R * G = 0 := by unfold R; rw [Matrix.sub_mul,Matrix.mul_assoc,he]; simp
  have hz : R * R = R := by
    calc
      _ = R * (1 - G * Gᴴ) := rfl
      _ = R := by rw [Matrix.mul_sub,← Matrix.mul_assoc,hy]; simp
  let W := Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) Gᴴ G R
  have hw : Wᴴ = W := by simp [W,fromBlocks_conjTranspose,hr]
  have hw' : W * W = 1 := by
    simp only [W,fromBlocks_multiply,he,hx,hy,hz,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add]
    rw [show G * Gᴴ + R = 1 from add_sub_cancel _ _,fromBlocks_one]
  refine ⟨W,by rw [hw,hw'],by rw [hw,hw'],?_⟩
  intro x
  let t := ∑ i, g i * x i
  have hx' : Gᴴ *ᵥ (fun i => (x i:ℂ)) = (fun _ => (t:ℂ)) := by
    ext j
    simp [Matrix.mulVec,dotProduct,G,t]
  change W *ᵥ Sum.elim (0 : Unit → ℂ) (fun i => (x i:ℂ)) = _
  simp only [W,fromBlocks_mulVec,show (Sum.elim (0 : Unit → ℂ) (fun i => (x i:ℂ))) ∘
      Sum.inl = (0 : Unit → ℂ) from rfl,
    show (Sum.elim (0 : Unit → ℂ) (fun i => (x i:ℂ))) ∘ Sum.inr = (fun i => (x i:ℂ)) from rfl,
    Matrix.mulVec_zero,zero_add,R,sub_mulVec,one_mulVec,← mulVec_mulVec,hx']
  funext a
  cases a with
  | inl => rfl
  | inr i => simp [t,G,Matrix.mulVec,dotProduct]

theorem first_column (r : I → ℝ) :
    ∃ W : Matrix (Unit ⊕ I) (Unit ⊕ I) ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
    W *ᵥ Sum.elim (fun _ => 0) (fun i => (r i:ℂ)) =
      Sum.elim (fun _ => (Real.sqrt (∑ i, (r i)^2):ℂ)) (fun _ => 0) ∧
    ∃ g : I → ℝ, ∀ x : I → ℝ, let t := ∑ i, g i * x i
      W *ᵥ Sum.elim (fun _ => 0) (fun i => (x i:ℂ)) =
        Sum.elim (fun _ => (t:ℂ)) (fun i => ((x i - g i*t : ℝ):ℂ)) := by
  obtain ⟨g,hg,ht,hn⟩ := unit_direction r (Real.sqrt (∑ i, (r i)^2))
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  obtain ⟨W,hw,hw',he⟩ := unitary_column g hn
  refine ⟨W,hw,hw',?_,g,he⟩
  rw [he]
  rw [ht]
  funext a
  cases a with
  | inl => rfl
  | inr i => simp only [Sum.elim_inr,hg i,sub_self,Complex.ofReal_zero]

end ChebyshevSelector
