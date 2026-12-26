import PairLength

noncomputable section
namespace SpinPair
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped SpinLattice GroupScales Filter
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 3000000

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}
  {p q c s u v ℓ a b r : ℝ}

theorem achieve (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ k, spinPairExact X Y p q c s k)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      spinOriginal X Y hx hy n (n-endpoint A n) 2
        (fun _ => exp (-(n:ℝ)*bandLevel p q s a b r ℓ)) := by
  have hL := (arc_level hp hp' hq hq' h).2.2
  obtain ⟨κ,ε,β,C,α,hk,he,hb,hC,ha,u₀⟩ := focus hp hp' hq hq' hc hs hu h hL
  have c₀ := zero_le_one.trans hC
  obtain ⟨δ,B,dp,du,f⟩ := fixed_profiles hk he ha hb c₀ hL
  obtain ⟨W,_,g⟩ := carriers hp hp' hq hq' hc hs hu h dp
  obtain ⟨A,hA,z⟩ := lengths hp hp' hq hq' ha hb hL W B
  refine ⟨A,hA,?_⟩
  filter_upwards [u₀,f,g,z] with n u₁ f₁ g₁ z₁
  obtain ⟨low,hd,e,t,near,far,first,second⟩ := u₁
  obtain ⟨hm,diff,err,small,gap,pr⟩ := f₁
  obtain ⟨twice,sub,l₁,l₂⟩ := z₁
  have hmn := Nat.sub_le n (endpoint α n)
  obtain ⟨car⟩ := g₁ _ (Nat.sub_le _ _) twice
  have mid := core hx hy basis sub hp hp' hq hq' hu he hb c₀ hd diff pr gap du car (exp_pos _)
    (first _ _ l₁ (exp_pos _)) (second _ _ l₂ (exp_pos _)) near
  have tail := transport hx hy basis sub (outside_response e t hp hp' hq hq' hu hm hmn hk hb c₀
    diff hd low far)
  apply final_channel hx hy basis hp hp' hq hq' hu (hm.trans_le hmn) err (e:=e) (f:=t)
  exact widen hp hp' hq hq' hu
    (merge mid tail (by linarith only [dp,small]) (fun i j => by ring))
    (by linarith only [du,small]) (by linarith only [du,small])

variable (hx : IsQuantumState X) (hy : IsQuantumState Y)
  (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X)
include hx hy hX hY hne

/-- A single channel with Kraus ranks at most two for every shorter target. -/
theorem rank_two :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n-endpoint A n →
      spinOriginal X Y hx hy n m 2 (fun _ => exp (-(n:ℝ)*arcRadius X Y)) := by
  obtain ⟨p,q,c,s,u,v,ℓ,a,b,r,hp,hp',hq,hq',hc,hs,unit,base,h,e,_⟩ :=
    arc_quantum X Y hx hy hX hY hne
  obtain ⟨W,hw,fx,fy⟩ := base
  obtain ⟨A,hA,g⟩ := achieve hx hy (spin_pair_change hw unit fx fy) hp hp' hq hq' hc hs unit h
  refine ⟨A,hA,?_⟩
  rw [e]
  filter_upwards [g] with n t
  exact fun _ le => shorten le t

/-- The critical loss has cube-root order at every fixed dimension at least two. -/
theorem fixed_dimension :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
        A * (n:ℝ)^((1:ℝ)/3) ≤ (windowDrop X Y n k:ℝ) ∧
        (windowDrop X Y n k:ℝ) ≤ B * (n:ℝ)^((1:ℝ)/3) := by
  obtain ⟨B,hB,g⟩ := rank_two hx hy hX hY hne
  refine ⟨B,hB,fun k hk => ?_⟩
  have h : 1 ≤ k := by omega
  obtain ⟨C,hC,l⟩ := window_drop_lower hx hy hX hY hne h
  let D := max 1 C
  have p : 1 ≤ D := le_max_left _ _
  have pos := zero_lt_one.trans_le p
  refine ⟨D⁻¹,by positivity,?_⟩
  filter_upwards [l,g] with n hn h₁
  have d := (window_min_iff hx hy (Nat.sub_le n (endpoint B n))).mpr (h₁ _ le_rfl)
  have j := (window_drop_iff hx hy h).mpr (d.trans hk)
  refine ⟨?_,(Nat.cast_le.mpr j).trans (Nat.floor_le (by positivity))⟩
  rw [inv_mul_le_iff₀ pos]
  apply le_of_not_gt
  intro lt
  have t := pow_lt_pow_left₀ lt (by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow,← rpow_mul_natCast (by positivity),
    show (1:ℝ)/3*((3:ℕ):ℝ)=1 by norm_num,rpow_one] at t
  have w : 1 ≤ D^2 := one_le_pow₀ p
  have b : C ≤ D^3 := (le_max_right 1 C).trans
    ((le_mul_of_one_le_right pos.le w).trans_eq (by ring))
  exact t.not_ge (hn.trans (mul_le_mul_of_nonneg_right b (by positivity)))

end SpinPair

#print axioms SpinPair.achieve
#print axioms SpinPair.rank_two
#print axioms SpinPair.fixed_dimension
