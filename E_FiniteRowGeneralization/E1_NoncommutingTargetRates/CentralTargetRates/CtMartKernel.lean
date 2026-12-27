import CtMartSwap

namespace CentralTargetRates
open Finset QuantumCommon

scoped notation "Route" => (fun {D : Type} [DecidableEq D] {k : ℕ}
    (M : (Fin k → D) → D → ℝ) (u : Fin k → D) (a : Unit ⊕ Fin k)
    (v : Fin k → D) (z : D) => ite (CutWord v z a = u) (M v z) 0)

scoped notation "SlotMass" => (fun {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}
    (M : (Fin k → D) → D → ℝ) (P : (Fin k → D) → (Unit ⊕ Fin k) → ℝ)
    (u : Fin k → D) => ∑ a, ∑ v, ∑ z, Route M u a v z * P v a)

scoped notation "FlatSlot" => (fun {D : Type} {k : ℕ}
    (_ : Fin k → D) (_ : Unit ⊕ Fin k) => 1 / ((k:ℝ)+1))

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}
local notation "W" => Fin k → D
local notation "A" => Unit ⊕ Fin k

omit [Fintype D] [DecidableEq D] in
theorem flat_total (v : W) : (∑ a : A, FlatSlot v a) = 1 := by
  simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [add_comm (1:ℝ),← mul_div_assoc,mul_one,div_self (by positivity)]

theorem slot_linear (M : W → D → ℝ) :
    ∃ L : (W → A → ℝ) →ₗ[ℝ] W → ℝ, ∀ P, L P = SlotMass M P := by
  refine ⟨{toFun := SlotMass M, map_add' := ?_, map_smul' := ?_},fun _ => rfl⟩
  · intro f g
    funext u
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  · intro r f
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      mul_left_comm _ _ _

theorem slot_mass_add (M : W → D → ℝ) (P Q : W → A → ℝ) (u : W) :
    SlotMass M (P+Q) u = SlotMass M P u + SlotMass M Q u := by
  obtain ⟨L,hL⟩ := slot_linear M
  rw [← hL,map_add,hL,hL,Pi.add_apply]

theorem slot_total (M : W → D → ℝ) (P : W → A → ℝ) :
    (∑ u, SlotMass M P u) = ∑ v, ∑ z, M v z * ∑ a, P v a := by
  dsimp only
  rw [sum_comm]
  simp only [mul_sum]
  conv_rhs =>
    enter [2,v]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp [ite_mul]

theorem slot_signed_fiber (p : D → ℝ) (g : W → ℝ) (j : Fin k) (z : D) (u : W) :
    (∑ v, (if CutWord v z (.inr j) = u then law p k v else 0) *
      Offset p g v (.inr j)) = 0 := by
  have h := cut_cancellation p g (fun x => if x = u then 1 else 0) j z
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem slot_diagonal (p : D → ℝ) (hs : ∑ a, p a = 1)
    (g : W → ℝ) (d : ℝ) (u : W) :
    SlotMass (fun v z => d * law p k v * p z) (Offset p g) u =
      d * law p k u * (g u - ∑ w, law p k w * g w) := by
  let f (a : A) := ∑ v, ∑ z,
    Route (fun x y => d * law p k x * p y) u a v z * Offset p g v a
  change ∑ a, f a = _
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  have h (j : Fin k) : f (.inr j) = 0 := by
    unfold f
    rw [sum_comm]
    refine sum_eq_zero fun z _ => ?_
    calc
      _ = (d * p z) * ∑ v, (if CutWord v z (.inr j) = u then law p k v else 0) *
          Offset p g v (.inr j) := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by dsimp only; split <;> ring
      _ = 0 := by rw [slot_signed_fiber,mul_zero]
  rw [sum_eq_zero (fun j _ => h j),add_zero]
  change (∑ v, ∑ z, (if v = u then d * law p k v * p z else 0) *
    Offset p g v (.inl ())) = _
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · simp only [ite_true,← sum_mul,← mul_sum,hs,mul_one]
    simp
  · intro v _ hv
    simp [hv]

theorem slot_baseline (p : D → ℝ) (hs : ∑ a, p a = 1)
    (d : ℝ) (u : W) :
    SlotMass (fun v z => d * law p k v * p z) (fun v => FlatSlot v) u = d * law p k u := by
  let H (a : A) := ∑ v, ∑ z, Route (fun x y => d * law p k x * p y) u a v z
  have h (a : A) : H a = d * law p k u := by
    cases a with
    | inl =>
      change (∑ v, ∑ z, if v = u then d * law p k v * p z else 0) = _
      rw [sum_comm]
      simp [← mul_sum,hs]
    | inr j =>
      let s (x : W × D) := (Function.update x.1 j x.2,x.1 j)
      have he : Function.Involutive s := by intro x; simp [s]
      let e := Equiv.ofBijective s he.bijective
      let F (x : W × D) := if x.1 = u then d * law p k x.1 * p x.2 else 0
      calc
        _ = ∑ x : W × D, F (e x) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
          have hr : law p k (Function.update v j z) * p (v j) = law p k v * p z := by
            unfold law
            rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul univ (fun i => p (v i)) (mem_univ j)]
            have h' : (∏ i ∈ univ.erase j, p (Function.update v j z i)) =
                ∏ i ∈ univ.erase j, p (v i) :=
              prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
            rw [h',Function.update_self]
            ring
          change (if Function.update v j z = u then d * law p k v * p z else 0) =
            if Function.update v j z = u then d * law p k (Function.update v j z) * p (v j) else 0
          rw [mul_assoc,mul_assoc,hr]
        _ = ∑ x, F x := e.sum_comp F
        _ = _ := by rw [Fintype.sum_prod_type,sum_comm]; simp [F,← mul_sum,hs]
  change (∑ a, ∑ v, ∑ z,
    Route (fun x y => d * law p k x * p y) u a v z * (1/((k:ℝ)+1))) = _
  simp only [← sum_mul]
  change (∑ a, H a) * _ = _
  simp only [h,sum_const,card_univ,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  ring

end CentralTargetRates
