import SpinLocal

noncomputable section
namespace SpinLattice
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped AngleContact Filter GroupScales
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 3200000

variable {p q c s u v ℓ a b r : ℝ}

theorem arrange (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2=1) (h : arcTie p q c s u v ℓ a b r)
    (hL : 0 < bandLevel p q s a b r ℓ) :
    ∃ A κ ε β C α D : ℝ, 0 < A ∧ 0 < κ ∧ 0 < ε ∧ 0 < β ∧ 1 ≤ C ∧ 0 < α ∧ 1 ≤ D ∧
      minimumLoss c s A κ ε β C ≤ D ∧ Local p q c s (bandLevel p q s a b r ℓ) A κ ε β C α D := by
  obtain ⟨T⟩ := setup hp hp' hq hq' hc hs unit h hL
  obtain ⟨A,hA,γ,hγ,F⟩ := uniform hp hp' hq hq' hc hs unit h T.rho
  have tie := h
  obtain ⟨_,_,_,_,_,_,ha,hb,_,_,_⟩ := tie
  obtain ⟨α,hα,G⟩ := widths T.rho T.eta T.tau ha hb
  let C := max 1 (spinUpper T.R / spinLower T.R)
  let β := min γ T.β₀
  have hβ : 0 < β := lt_min hγ T.beta
  let D := max 1 (minimumLoss c s A T.η T.ε β C)
  have hD : 1 ≤ D := le_max_left _ _
  have lo : scaleStart T.η T.ε β C 6 0 ≤ D :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨A,T.η,T.ε,β,C,α,D,hA,T.eta,T.eps,hβ,le_max_left _ _,hα,hD,le_max_right _ _,?_⟩
  filter_upwards [F,G,loss_scale hβ T.delta T.radius] with n f g z
  intro m hm hmn hl d₀ d₁
  let d := ((n-m:ℕ):ℝ)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hm.trans_le hmn
  have t := log_nonneg (show 1 ≤ (n:ℝ)+1 by linarith)
  have d₂ := (mul_le_mul_of_nonneg_right lo t).trans d₀
  have hd := (scale_initial hn T.eps d₂).1
  have hw := (scale_rounding hn T.eps d₂).1
  obtain ⟨sz,cost,w⟩ := z m hl d ((le_mul_of_one_le_left t hD).trans d₀)
  obtain ⟨X,x,o⟩ := clip n p (bandLevel p q s a b r ℓ) r (u^2) T.ρ
  obtain ⟨Y,y,O⟩ := clip n q (bandLevel p q s a b r ℓ) r ((s*v-c*u)^2) T.ρ
  obtain ⟨outside,tall⟩ := f m hm hmn hl β (min_le_left _ _) X Y x y
  refine ⟨X,Y,?_,outside⟩
  intro k i j
  have hs₀ := (mul_le_mul_of_nonneg_right T.tall (Nat.cast_nonneg (α:=ℝ) n)).trans (tall k i j)
  obtain ⟨L,hP,cube,t₀,t₁,t₂⟩ := g _ hs₀ d d₁
  exact T.box hp hp' hq hq' hc unit h X Y x y o O hm hmn (le_max_right _ _)
    (min_le_right _ _) d rfl hd hw sz cost w k i j hP cube t₀ t₁ t₂

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}

theorem critical_upper (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ D C : ℝ, 1 ≤ D ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      D * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) →
      ∃ K : ℕ, (K:ℝ) ≤ C*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
        spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*arcRadius X Y)) := by
  obtain ⟨p,q,c,s,u,v,ℓ,a,b,r,hp,hp',hq,hq',hc,hs,unit,base,h,e,_⟩ :=
    arc_quantum X Y hx hy hX hY hne
  have hL := (arc_quantum_unique X Y hx hy hX hY hne).1
  obtain ⟨W,hw,fx,fy⟩ := base
  obtain ⟨A,κ,ε,β,C,α,D,hA,hκ,he,hβ,hC,hα,hD,lower,sel⟩ :=
    arrange hp hp' hq hq' hc hs unit h (e ▸ hL)
  refine ⟨D,heightBound κ ε α,hD,by unfold heightBound; positivity,?_⟩
  rw [e]
  exact deliver hx hy (spin_pair_change hw unit fx fy) hp hp' hq hq' hc hs unit hA hκ
    he hβ hC hα (e ▸ hL) lower sel

end SpinLattice
