import QuantumCommon.JdFill
import QuantumCommon.JdGramAux
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000
variable {I O E τ : Type} {δ : τ → Type}
    [Fintype I] [Fintype O] [Fintype E] [Fintype τ] [∀ j, Fintype (δ j)]
    [DecidableEq τ] [DecidableEq I] [DecidableEq O] [DecidableEq (Σ j, δ j)]


omit [Fintype τ] in
theorem jdDiag_entry (j : τ) (X : Matrix (δ j) (δ j) ℂ) (x y : Σ t, δ t) :
    (insertCol (δ := δ) j * X * (insertCol (δ := δ) j)ᴴ) x y =
      if hx : x.1 = j then if hy : y.1 = j then
        X (hx ▸ x.2) (hy ▸ y.2) else 0 else 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  by_cases ha : a = j
  · subst a
    by_cases hc : c = j
    · subst c
      have he (u v : δ j) : (⟨j,u⟩ : Σ i, δ i) = ⟨j,v⟩ ↔ u = v := by simp [Sigma.mk.injEq]
      simp [Matrix.mul_apply,insertCol,Matrix.one_apply]
      rw [Finset.sum_eq_single d,ite_eq_left rfl,Finset.sum_eq_single b,ite_eq_left rfl]
      · intro k _ hk; exact ite_eq_right (mt (he _ _).mp (Ne.symm hk))
      · simp
      · intro k _ hk; exact ite_eq_right (mt (he _ _).mp hk)
      · simp
    · have he (k : δ j) : (⟨j,k⟩ : Σ i, δ i) ≠ ⟨c,d⟩ :=
        fun e => hc (congrArg Sigma.fst e.symm)
      simp [Matrix.mul_apply,insertCol,Matrix.one_apply,he,hc]
  · have he (k : δ j) : (⟨a,b⟩ : Σ i, δ i) ≠ ⟨j,k⟩ :=
      fun e => ha (congrArg Sigma.fst e)
    simp [Matrix.mul_apply,insertCol,Matrix.one_apply,he,ha]

theorem jdDiag_zero (j k : τ) (X : Matrix (δ j) (δ j) ℂ) (Y : Matrix (δ k) (δ k) ℂ)
    (h : j ≠ k) :
    (insertCol (δ := δ) j * X * (insertCol (δ := δ) j)ᴴ) * (insertCol (δ := δ) k * Y * (insertCol (δ := δ) k)ᴴ) = 0 := by
  ext x y : 1
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z.1 = j
  · rw [jdDiag_entry (δ := δ) k, dite_eq_right (fun ht => h (hz.symm.trans ht)),mul_zero]
  · rw [jdDiag_entry (δ := δ) j]
    split <;> simp

theorem jdDiag_sum (D : Matrix (Σ i, δ i) (Σ i, δ i) ℂ)
    (ho : ∀ x y : Σ j, δ j, x.1 ≠ y.1 → D x y = 0) :
    (∑ j : τ, insertCol (δ := δ) j * D.submatrix (Sigma.mk j) (Sigma.mk j) * (insertCol (δ := δ) j)ᴴ) = D := by
  ext x y : 1
  rw [Matrix.sum_apply,Finset.sum_eq_single x.1]
  · rw [jdDiag_entry]
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    by_cases e : a = c
    · subst c; simp
    · simp [Ne.symm e,ho ⟨a,b⟩ ⟨c,d⟩ e]
  · intro j _ hj
    rw [jdDiag_entry, dite_eq_right (Ne.symm hj)]
  · simp

theorem jdDiag_exact [Nonempty O] (A : Matrix I (Σ i, δ i) ℂ)
    (T : (i : τ) → Matrix (δ i) (δ i) ℂ) (Y : τ → Matrix O O ℂ)
    (L : E → Matrix O (Σ i, δ i) ℂ)
    (hx : ∀ j, (columns A j * T j * (columns A j)ᴴ).trace = 1)
    (hy : ∀ j, IsQuantumState (Y j))
    (ho : ∀ x y : Σ j, δ j, x.1 ≠ y.1 → (Aᴴ*A - ∑ e, (L e)ᴴ * L e) x y = 0)
    (hp : ∀ j, ((Aᴴ*A - ∑ e, (L e)ᴴ * L e).submatrix (Sigma.mk j) (Sigma.mk j)).PosSemidef)
    (hz : ∀ j, (Y j - ∑ e, columns (L e) j * T j * (columns (L e) j)ᴴ).PosSemidef) :
    Exact (fun j => columns A j * T j * (columns A j)ᴴ) Y := by
  let D := Aᴴ*A - ∑ e, (L e)ᴴ * L e
  let G := fun j : τ => insertCol (δ := δ) j * D.submatrix (Sigma.mk j) (Sigma.mk j) *
    (insertCol (δ := δ) j)ᴴ
  let U := fun j => insertCol (δ := δ) j * T j * (insertCol (δ := δ) j)ᴴ
  have he : (fun j => columns A j * T j * (columns A j)ᴴ) =
      (fun j => A * U j * Aᴴ) := funext fun j => (jdGram_restrict _ _ _).symm
  rw [he]
  refine jdResidual_exact A U Y L G ?_ hy ?_ ?_ ?_ ?_
  · simpa only [U,jdGram_restrict] using hx
  · rw [show ∑ j, G j = D from jdDiag_sum D ho]
    unfold D
    abel
  · intro j k h
    unfold G U
    rw [jdDiag_zero _ _ _ _ h,trace_zero]
  · exact fun j => (hp j).mul_mul_conjTranspose_same _ 
  · simpa only [U,jdGram_restrict] using hz

def JdDiag (A : Matrix I (Σ i, δ i) ℂ)
    (T : (i : τ) → Matrix (δ i) (δ i) ℂ) (Y : τ → Matrix O O ℂ) : Prop :=
  ∃ (r : ℕ) (L : Fin r → Matrix O (Σ i, δ i) ℂ),
    (∀ x y : Σ j, δ j, x.1 ≠ y.1 → (Aᴴ*A - ∑ e, (L e)ᴴ * L e) x y = 0) ∧
    (∀ j, ((Aᴴ*A - ∑ e, (L e)ᴴ * L e).submatrix (Sigma.mk j) (Sigma.mk j)).PosSemidef) ∧
    ∀ j, (Y j - ∑ e, columns (L e) j * T j * (columns (L e) j)ᴴ).PosSemidef

theorem jdDiag_iff [Nonempty O] (A : Matrix I (Σ i, δ i) ℂ)
    (T : (i : τ) → Matrix (δ i) (δ i) ℂ) (Y : τ → Matrix O O ℂ)
    (hx : ∀ j, (columns A j * T j * (columns A j)ᴴ).trace = 1)
    (hy : ∀ j, IsQuantumState (Y j)) :
    Exact (fun j => columns A j * T j * (columns A j)ᴴ) Y ↔ JdDiag A T Y := by
  constructor
  · intro h
    let D := fun j => insertCol (δ := δ) j * T j * (insertCol (δ := δ) j)ᴴ
    have he : (fun j => columns A j * T j * (columns A j)ᴴ) =
        (fun j => A * D j * Aᴴ) := funext fun j => (jdGram_restrict _ _ _).symm
    rw [he] at h
    obtain ⟨r,L,_,hg,hu⟩ := (gram_family_iff _ Fintype.card_pos A D Y).mp
      ((unrestricted_iff _ _).mp h)
    refine ⟨r,L,?_,?_,?_⟩
    · simp [hg]
    · intro j
      rw [hg,sub_self,submatrix_zero]
      exact PosSemidef.zero
    · intro j
      have hh := hu j
      simp only [D,jdGram_restrict] at hh
      rw [hh,sub_self]
      exact PosSemidef.zero
  · rintro ⟨r,L,ho,hp,hz⟩
    exact jdDiag_exact A T Y L hx hy ho hp hz

end QuantumCommon
