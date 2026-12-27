import AcoLog

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {p q : ℕ} {u v : ℝ}

abbrev Carrier (q : ℕ) := Flag × Fin q

def catPair (hp : p < q) (i : Fin q) : Carrier q :=
  if h : p+i.val < q then ((false,false),⟨p+i.val,h⟩)
  else ((true,false),⟨p+i.val-q,by omega⟩)

theorem cat_pair_not (hp : p < q) (i : Fin q) : (catPair hp i).1 ≠ special := by
  unfold catPair
  split <;> simp [special]

theorem cat_pair_inj (hp : p < q) : Function.Injective (catPair hp) := by
  intro i j h
  unfold catPair at h
  split_ifs at h <;> simp at h <;> exact Fin.ext (by omega)

def catBack (hp : p < q) (x : Carrier q) : Fin q :=
  if h : p ≤ x.2.val then ⟨x.2.val-p,by omega⟩
  else ⟨q+x.2.val-p,by omega⟩

theorem cat_back_pair (hp : p < q) (i : Fin q) : catBack hp (catPair hp i) = i := by
  apply Fin.ext
  unfold catPair
  split <;> unfold catBack <;> dsimp only <;> split <;> simp only <;> omega

def catSwap (hp : p < q) (x : Carrier q) : Carrier q :=
  if x.1 = special then catPair hp x.2
  else if catPair hp (catBack hp x) = x then (special,catBack hp x)
  else x

theorem cat_swap_special (hp : p < q) (i : Fin q) :
    catSwap hp (special,i) = catPair hp i := by simp [catSwap]

theorem cat_swap_pair (hp : p < q) (i : Fin q) :
    catSwap hp (catPair hp i) = (special,i) := by
  rw [catSwap,ite_eq_right (cat_pair_not hp i),cat_back_pair,ite_eq_left rfl]

theorem cat_swap_twice (hp : p < q) (x : Carrier q) : catSwap hp (catSwap hp x) = x := by
  by_cases h : x.1 = special
  · obtain ⟨a,i⟩ := x
    change a = special at h
    rw [h,cat_swap_special,cat_swap_pair]
  by_cases hc : ∃ i, catPair hp i = x
  · obtain ⟨i,rfl⟩ := hc
    rw [cat_swap_pair,cat_swap_special]
  have he : catSwap hp x = x := by rw [catSwap,ite_eq_right h,ite_eq_right (fun e => hc ⟨_,e⟩)]
  rw [he,he]

def catPlaceCore (div : ℝ → ℝ → ℝ) (t : ℝ) (x : Carrier q) : ℝ :=
  pos t x.1 + div (x.2.val:ℝ) q

scoped notation "catPlace" => catPlaceCore (fun a b : ℝ => a/b)

theorem cat_place_pair (hp : p < q) (i : Fin q) :
    catPlace ((p:ℝ)/q) (catPair hp i) = catPlace ((p:ℝ)/q) (special,i) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold catPair
  split
  · simp [catPlaceCore,pos,special,add_div]
  · next h =>
      simp [catPlaceCore,pos,special,Nat.cast_sub (le_of_not_gt h)]
      field_simp
      ring

theorem cat_place_swap (hp : p < q) (x : Carrier q) :
    catPlace ((p:ℝ)/q) (catSwap hp x) = catPlace ((p:ℝ)/q) x := by
  by_cases h : x.1 = special
  · obtain ⟨a,i⟩ := x
    change a = special at h
    rw [h,cat_swap_special,cat_place_pair]
  by_cases hc : ∃ i, catPair hp i = x
  · obtain ⟨i,rfl⟩ := hc
    rw [cat_swap_pair,cat_place_pair]
  rw [catSwap,ite_eq_right h,ite_eq_right (fun e => hc ⟨_,e⟩)]

end ArithmeticCriticalObstruction

