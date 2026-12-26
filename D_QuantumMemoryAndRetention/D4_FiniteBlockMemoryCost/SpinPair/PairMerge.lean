import PairTransport
noncomputable section
namespace SpinPair

open BlockDiagMemory QuantumCommon SpinGrouped PairedDelivery
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix
set_option maxHeartbeats 1350000

variable {E D F I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype D] [Fintype F] [Fintype I] [Fintype J]
  {m : ℕ} {r t u p q c s x y z a b v : ℝ}
  {w : I → ℝ} {f : J → ℝ} {P Q X : I → J → ℂ}

abbrev Delivered (p q c s : ℝ) (m : ℕ) (w : I → ℝ) (f : J → ℝ) (P : I → J → ℂ)
    (r x y : ℝ) := Realizes w f P 2 r
      (allocation p x (1 : Spin m)) (allocation q y (spinTurn c s m))

theorem alloc_mono {A : Spin m} (hp : 0 < p) (hp' : p < 1/2)
    (h : Aᴴ * A = 1) (le : x ≤ y) : allocation p x A ≤ allocation p y A :=
  smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr le)
    (coordinates_state (density_state hp hp' h)).1

theorem alloc_nonneg {A : Spin m} (hp : 0 < p) (hp' : p < 1/2)
    (h : Aᴴ * A = 1) (le : 0 ≤ x) : 0 ≤ allocation p x A :=
  smul_nonneg (Complex.zero_le_real.mpr le) (coordinates_state (density_state hp hp' h)).1

theorem merge_side {A : D → I → E} {B : F → I → E}
    (h : GroupSampling.SideBound A r) (g : GroupSampling.SideBound B t) (l : r+t ≤ u) :
    GroupSampling.SideBound (Sum.elim A B) u := by
  intro x
  rw [Fintype.sum_sum_type]
  apply le_trans (add_le_add (h x) (g x))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem merge (h : Delivered p q c s m w f P r x y) (g : Delivered p q c s m w f Q t a b)
    (l : r+t ≤ u) (e : ∀ i j, P i j + Q i j = X i j) :
    Delivered p q c s m w f X u (x+a) (y+b) := by
  obtain ⟨D,iD,A,B,h₁,h₂,cr,rk,wa,wb⟩ := h
  obtain ⟨F,iF,U,V,g₁,g₂,dr,sk,wc,wd⟩ := g
  refine ⟨_,inferInstance,_,_,merge_side h₁ g₁ l,merge_side h₂ g₂ l,?_,add_width rk sk,?_,?_⟩
  · intro i j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,cr,dr,e]
  · rw [add_output,allocation,Complex.ofReal_add]
    exact (add_le_add wa wc).trans_eq (_root_.add_smul (x:ℂ) (a:ℂ)
      (operator (spinSpace m) (density p (1 : Spin m)))).symm
  rw [add_output,allocation,Complex.ofReal_add]
  exact (add_le_add wb wd).trans_eq (_root_.add_smul (y:ℂ) (b:ℂ)
    (operator (spinSpace m) (density q (spinTurn c s m)))).symm

theorem widen (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (h : Delivered p q c s m w f X r x y)
    (le : x ≤ a) (ri : y ≤ b) : Delivered p q c s m w f X r a b := by
  obtain ⟨D,iD,A,B,h₁,h₂,cr,rk,wa,wb⟩ := h
  exact ⟨_,inferInstance,_,_,h₁,h₂,cr,rk,wa.trans (alloc_mono hp hp' (by simp) le),
    wb.trans (alloc_mono hq hq' (spin_turn_unit m hu) ri)⟩

end SpinPair
