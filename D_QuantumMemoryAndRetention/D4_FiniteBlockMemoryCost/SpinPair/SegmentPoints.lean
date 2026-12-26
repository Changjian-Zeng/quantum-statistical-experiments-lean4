import WindowWidth

noncomputable section
namespace SegmentProjection
open GroupWidth Finset
open scoped InnerProductSpace

variable {m p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def point (a : Fin p) (k : Fin (m+1)) (r : Fin p) : ℤ :=
  ((k.val*p+r.val : ℕ) : ℤ) - a.val

def block (e : ℤ → E) (a : Fin p) (k : Fin (m+1)) : E :=
  (p : ℂ)⁻¹ • ∑ r, e (point a k r)

def Standard (m p : ℕ) (e : ℤ → E) : Prop :=
  ∀ x y : ℤ, -(p:ℤ) ≤ x → x < (m:ℤ)+p → -(p:ℤ) ≤ y → y < (m:ℤ)+p →
    ⟪e x,e y⟫_ℂ = if x = y then 1 else 0

theorem point_eq (a : Fin p) {k l : Fin (m+1)} {r s : Fin p} (h : point a k r = point a l s) :
    k = l ∧ r = s := by
  unfold point at h
  have eq : k.val*p+r.val = l.val*p+s.val := by omega
  have kl : k.val = l.val := by
    rcases lt_trichotomy k.val l.val with b|b|b
    · have h' := Nat.mul_le_mul_right p (show k.val+1 ≤ l.val from b)
      rw [Nat.succ_mul] at h'
      omega
    · exact b
    · have h' := Nat.mul_le_mul_right p (show l.val+1 ≤ k.val from b)
      rw [Nat.succ_mul] at h'
      omega
  rw [kl] at eq
  exact ⟨Fin.ext kl,Fin.ext (Nat.add_left_cancel eq)⟩

theorem point_near (a : Fin p) (i : Fin m) (r : Fin p) :
    |point a (segment m a i) r - (i.val:ℤ)| < (p:ℤ) := by
  obtain ⟨l,h⟩ := (segment_eq_iff a i _).mp rfl
  rw [Nat.succ_mul] at h
  unfold point
  rw [abs_lt]
  omega

theorem point_inside (a : Fin p) (i : Fin m) (r : Fin p) :
    -(p:ℤ) ≤ point a (segment m a i) r ∧ point a (segment m a i) r < (m:ℤ)+p := by
  have h := abs_lt.mp (point_near a i r)
  omega

theorem block_mem {e : ℤ → E} {a : Fin p} {i : Fin m} {S : Submodule ℂ E}
    (hs : ∀ x : ℤ, |x - (i.val:ℤ)| < (p:ℤ) → e x ∈ S) :
    block e a (segment m a i) ∈ S := by
  exact S.smul_mem _ (S.sum_mem fun r _ => hs _ (point_near a i r))

variable [NeZero p]

def residue (i : Fin m) (a : Fin p) : Fin p := Fin.ofNat p i.val + a

theorem anchor (a : Fin p) (i : Fin m) :
    point a (segment m a i) (residue i a) = i.val := by
  have r : (residue i a).val = (i.val+a.val)%p := by
    rw [residue,Fin.val_add]
    exact Nat.mod_add_mod i.val p a.val
  rw [point,r]
  have h : (segment m a i).val*p + (i.val+a.val)%p = i.val+a.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (i.val+a.val) p
  rw [h]
  omega

theorem point_shift (a : Fin p) (i : Fin m) (r : Fin p) :
    point a (segment m a i) r = (i.val:ℤ) + r.val - (residue i a).val := by
  have h := anchor a i
  unfold point at h ⊢
  omega

theorem rotated_injective (a t : Fin p) :
    Function.Injective (fun i : Fin m => point a (segment m a i) (residue i a + t)) := by
  intro i j eq
  obtain ⟨h₁,h₂⟩ := point_eq a eq
  have v : residue i a = residue j a := add_right_cancel h₂
  have h := anchor a i
  rw [h₁,v,anchor] at h
  omega

end SegmentProjection
