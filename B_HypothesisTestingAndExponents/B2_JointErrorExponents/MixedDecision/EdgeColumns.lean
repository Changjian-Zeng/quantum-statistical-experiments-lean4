import JointSlots

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
variable {d n : ℕ} {A B J : Mat (Fin d)}

structure EdgeColumns (A B J : Mat (Fin d)) (t r : ℝ) where
  size : ℕ
  U : Matrix (Fin d) (Fin size) ℂ
  a : Fin size → ℝ
  b : Fin size → ℝ
  orth : Uᴴ * U = 1
  proj : U * Uᴴ = J
  left : A * U = U * diagonal (fun k => (a k : ℂ))
  right : B * U = U * diagonal (fun k => (b k : ℂ))
  boundA : ∀ k, t ≤ a k ∧ a k ≤ r
  boundB : ∀ k, t ≤ b k ∧ b k ≤ r

variable {t r : ℝ}

def EdgeColumns.swap (h : EdgeColumns A B J t r) : EdgeColumns B A J t r :=
  ⟨h.size,h.U,h.b,h.a,h.orth,h.proj,h.right,h.left,h.boundB,h.boundA⟩

def EdgeColumns.empty (A B : Mat (Fin d)) (t r : ℝ) : EdgeColumns A B 0 t r :=
  ⟨0,0,Fin.elim0,Fin.elim0,Subsingleton.elim _ _,by simp,by simp,by simp,
    fun k => Fin.elim0 k,fun k => Fin.elim0 k⟩

theorem slot_take {U : Mat (Fin d)} {a : Fin d → ℝ}
    (h : A * U = U * diagonal (fun k => (a k : ℂ))) (f : Fin n → Fin d) (x : ℝ) :
    x • A * U.submatrix id f =
      U.submatrix id f * diagonal (fun k => ((x * a (f k) : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.smul_mul,Matrix.smul_apply,mul_diagonal]
  change x • (A * U) i (f j) = U i (f j) * _
  rw [h,mul_diagonal,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem slot_ne_zero {U : Mat (Fin d)} (hl : Uᴴ * U = 1) (k : Fin d) :
    (fun i => U i k) ≠ 0 := by
  intro h
  have z (i) : U i k = 0 := congrFun h i
  have e := congrArg (fun T : Mat (Fin d) => T k k) hl
  simp [Matrix.mul_apply,z] at e

theorem slot_action {U : Mat (Fin d)} {a : Fin d → ℂ}
    (h : A * U = U * diagonal a) (k : Fin d) :
    A *ᵥ (fun i => U i k) = a k • (fun i => U i k) := by
  funext i
  change (A * U) i k = a k * U i k
  rw [h,mul_diagonal,mul_comm]

theorem edge_with_levels (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : J.IsHermitian) (he : J * J = J)
    (h : Commute A B) (ga : Commute J A) (gb : Commute J B) (x y : ℝ)
    (g : ∀ v : Fin d → ℂ, v ≠ 0 → ∀ a b : ℝ, A *ᵥ v = (a:ℂ) • v →
      B *ᵥ v = (b:ℂ) • v → J *ᵥ v = v →
      (t ≤ x * a ∧ x * a ≤ r) ∧ (t ≤ y * b ∧ y * b ≤ r)) :
    Nonempty (EdgeColumns (x • A) (y • B) J t r) := by
  obtain ⟨U,a,b,z,hl,hr,hx,hy,hz⟩ := joint_slots ha hb hj h ga gb
  let K := {i // z i = 1}
  let f := (Fintype.equivFin K).symm
  let u := fun k => (f k).val
  have q := slot_projection hl hr he hz
  have s (k : Fin (Fintype.card K)) :=
    g _ (slot_ne_zero hl (u k)) (a (u k)) (b (u k))
      (slot_action hx (u k)) (slot_action hy (u k))
      (by rw [slot_action hz,show z (u k) = 1 from (f k).property,one_smul])
  exact ⟨⟨_,U.submatrix id u,fun k => x * a (u k),fun k => y * b (u k),q.1,q.2,
    slot_take hx u x,slot_take hy u y,fun k => (s k).1,fun k => (s k).2⟩⟩

end MultipleDecisions
