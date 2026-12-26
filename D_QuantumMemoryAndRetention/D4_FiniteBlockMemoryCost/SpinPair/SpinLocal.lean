import SpinSetup

noncomputable section
namespace SpinLattice
open Real QuantumCommon SpinGrouped AngleContact Filter GroupScales
set_option maxHeartbeats 3000000

variable {n m : ℕ} {p q c s u v ℓ a b r L β C : ℝ}

theorem Setup.box (T : Setup p q c s u v ℓ a b r)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (unit : c^2+s^2 = 1) (tie : arcTie p q c s u v ℓ a b r)
    (e : Cut n p (bandLevel p q s a b r ℓ)) (f : Cut n q (bandLevel p q s a b r ℓ))
    (ei : Inner e r (u^2) T.ρ) (fi : Inner f r ((s*v-c*u)^2) T.ρ)
    (eo : Ordered e) (fo : Ordered f)
    (hm : 0 < m) (hmn : m ≤ n) (hC : spinUpper T.R / spinLower T.R ≤ C)
    (hβ : β ≤ T.β₀) (d : ℝ) (diff : d = ((n-m:ℕ):ℝ)) (hd : 1 ≤ d)
    (hw : 0 < ⌊T.ε*d⌋₊)
    (size : 1 ≤ T.R*m) (cost : -log T.R ≤ β*d) (gd : 4 ≤ T.δ*d)
    (j : Block n) (he : 0 < e.count j) (hf : 0 < f.count j)
    (hL : 0 < L) (cube : L^3 = ((n-2*j.val:ℕ):ℝ))
    (tle : 4*(a+b)*log ((n:ℝ)+1) ≤ T.η*L)
    (wide : (2+T.τ)*d+2 < T.η*L)
    (fit : (T.τ+10)*d+4 ≤ T.ρ*((n-2*j.val:ℕ):ℝ)) :
    Nonempty (e.Box f m j c s T.η T.ε β C d) := by
  have hn := hm.trans_le hmn
  obtain ⟨k,target,hk⟩ := scaled_block hn hmn j
  rw [← diff] at hk
  have hr := tie
  obtain ⟨_,_,_,_,_,_,_,_,hz,hz',_⟩ := hr
  obtain ⟨i₁,h₁,l₁,s₁⟩ := eo j
  obtain ⟨i₂,h₂,l₂,s₂⟩ := fo j
  obtain ⟨U,eu,row⟩ := shift e j i₁ he h₁ l₁ s₁
    (fun i => ((ei j _).mp ⟨i,rfl⟩).2.1) rfl hk
    T.left T.left' hz hz' T.tau T.eps T.limit hd fit
  obtain ⟨V,fv,col⟩ := shift f j i₂ hf h₂ l₂ s₂
    (fun i => ((fi j _).mp ⟨i,rfl⟩).2.1) rfl hk
    T.right T.right' hz hz' T.tau T.eps T.limit hd fit
  have dd := zero_lt_one.trans_le hd
  have close : |(j.val:ℝ)/n-r| < T.ρ := ((ei j _).mp ⟨⟨0,he⟩,rfl⟩).1
  obtain ⟨t₁,t₂,r₁,r₂⟩ := T.energy _ close
  have step : 2*d*|(j.val:ℝ)/n-r|+2 ≤ T.δ*d := by
    linarith only [gd,mul_le_mul_of_nonneg_right (close.le.trans T.inner) dd.le]
  have spread : (⌊T.ε*d⌋₊:ℝ)+1 ≤ T.δ*d := by
    linarith only [gd,Nat.floor_le (mul_pos T.eps dd).le,
      mul_le_mul_of_nonneg_right T.spread dd.le]
  refine ⟨⟨k,U,V,eu,fv,T.R,-((1-2*r)*u^2)+T.τ,-((1-2*r)*(s*v-c*u)^2)+T.τ,
    T.radius,hC,size,cost,t₁,t₂,target,row,col,by linarith only [hβ,r₁],
    by linarith only [hβ,r₂],?_⟩⟩
  obtain ⟨_,x,y⟩ := tie_radius hc unit tie
  have dp := points hp hp' hq hq' tie hn j e f ei fi U V eu fv T.coord hL cube tle
  apply T.grid j k U V hd (diff.trans (Nat.cast_sub hmn)) hL cube T.narrow le_rfl
    hw spread wide step target _ _ dp
  · rw [x]
    exact row
  · rw [y]
    exact col

end SpinLattice
