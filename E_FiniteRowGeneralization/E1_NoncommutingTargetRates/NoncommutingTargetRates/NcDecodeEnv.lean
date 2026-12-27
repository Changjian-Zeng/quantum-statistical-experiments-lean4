import NcDecodeMatrix

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}

scoped notation "TapeCP" => (fun {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] (V : Matrix (B × E) A ℂ) =>
    CPMap.mk (Fintype.card E) (fun i =>
      Matrix.of fun b a => V (b,Equiv.symm (Fintype.equivFin E) i) a))

variable {A B C E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq F]

theorem tape_kraus (V : Matrix (B × E) A ℂ) : (TapeCP V).krausSum = Vᴴ * V := by
  unfold CPMap.krausSum
  rw [← (Fintype.equivFin E).sum_comp]
  ext i j
  simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  exact sum_comm

theorem tape_apply (V : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) (a b : B) :
    (TapeCP V).apply X a b = ∑ e, (V * X * Vᴴ) (a,e) (b,e) := by
  unfold CPMap.apply
  rw [← (Fintype.equivFin E).sum_comp]
  simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]

theorem tape_restrict (V : Matrix (B × E) A ℂ) (Z : Matrix A C ℂ) (X : Matrix C C ℂ) :
    (TapeCP V).apply (Z * X * Zᴴ) = (TapeCP (V*Z)).apply X := by
  ext i j
  simp only [tape_apply,conjTranspose_mul, Matrix.mul_assoc]

theorem tape_embed (V : Matrix (B × E) A ℂ) (f : E → F) (hf : Function.Injective f)
    (X : Matrix A A ℂ) :
    (TapeCP (BMat (Prod.map (id : B → B) f) * V)).apply X = (TapeCP V).apply X := by
  let T := BMat (Prod.map (id : B → B) f)
  have he (b : B) (e : E) (i : A) : (T * V) (b,f e) i = V (b,e) i := by
    rw [Matrix.mul_apply,sum_eq_single (b,e)]
    · simp [T]
    · rintro ⟨a,k⟩ _ hn
      have hh : (b,f e) ≠ (a,f k) := fun h =>
        hn (Prod.ext (congrArg Prod.fst h).symm (hf (congrArg Prod.snd h).symm))
      simp [T,hh]
    · simp
  have hz (b : B) (z : F) (hz : z ∉ Set.range f) (i : A) : (T * V) (b,z) i = 0 := by
    have hu (e : E) : z ≠ f e := fun hp => hz ⟨e,hp.symm⟩
    simp [T,Matrix.mul_apply,Fintype.sum_prod_type,hu]
  ext a b
  rw [tape_apply,tape_apply]
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro z h
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun i _ => by rw [Matrix.conjTranspose_apply,hz b z h,star_zero,mul_zero]
  · intro e
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,he,Matrix.mul_apply,Matrix.mul_apply]
    exact congrArg (· * star (V (b,e) i)) (sum_congr rfl (fun j _ =>
      congrArg (· * X j i) (he a e j).symm))

end NoncommutingTargetRates
