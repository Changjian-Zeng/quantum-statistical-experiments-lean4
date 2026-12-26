import QuantumCommon.AtGrid
noncomputable section
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000

theorem atRound_step {G : ℝ → Prop} {D L e x y : ℝ}
    (hG : AtRound L e G) (he : 0 ≤ e) (hl : 0 < L)
    (hd : 0 ≤ D) (hx : 0 ≤ x) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ u, G u ∧ ∀ a ∈ Set.Icc (0:ℝ) D, ∃ w ∈ Set.Icc (0:ℝ) 1,
      ∀ z ∈ Set.Icc (0:ℝ) 1,
        4*L*(z-u)*(a-x) + atEnergy L D w z ≤ atEnergy L D y z + D*(1+2*e) := by
  by_cases h : D ≤ x
  · refine ⟨0,hG.1,fun a ha => ⟨y,hy,fun z hz => ?_⟩⟩
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*L*(z-0) from
      mul_nonneg (by positivity) (by simpa using hz.1)) (sub_nonpos.mpr (ha.2.trans h))
    linarith only [hh,show 0 ≤ D*(1+2*e) by positivity]
  have hd' : 0 < D := by linarith
  obtain ⟨u,hg,h₁,h₂⟩ := hG.2 y hy
  refine ⟨u,hg,fun a ha => ⟨_,atClip_mem (y+(a-x)/(2*L*D)),fun z hz => ?_⟩⟩
  have lo : -D ≤ a-x := by linarith [ha.1]
  have hi : a-x ≤ D := by linarith [ha.2]
  have hh := atClip_step hd' hl hz y _ lo hi
  have hm : |2*L*(u-y)*(a-x)| ≤ e*D := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨h₁,h₂⟩) (abs_le.mpr ⟨lo,hi⟩) (abs_nonneg _) he
  linarith only [hh,(abs_le.mp hm).1]

theorem atGrid_path {J : Type} {A B C : J → ℝ} {G : ℝ → Prop}
    {D E x y L e t : ℝ}
    (hG : AtRound L e G) (he : 0 ≤ e) (hl : 0 < L)
    (hd : 0 ≤ D) (hf : 0 ≤ E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ j, A j ∈ Set.Icc (0:ℝ) D) (hb : ∀ j, B j ∈ Set.Icc (0:ℝ) E)
    (h : ∀ u v, G u → G v → ∃ j, C j + u*(A j-x) + v*(B j-y) ≤ t)
    (n : ℕ) (r s : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ f : Fin n → J, ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
      4*L*(∑ i, (C (f i)+u*(A (f i)-x)+v*(B (f i)-y)-t)) ≤
        atEnergy L D r u + atEnergy L E s v + n*((D+E)*(1+2*e)) := by
  induction n generalizing r s with
  | zero =>
    refine ⟨Fin.elim0,fun u v _ _ => ?_⟩
    simp only [Fintype.sum_empty,Nat.cast_zero,zero_mul,add_zero,mul_zero]
    unfold atEnergy
    positivity
  | succ n ih =>
    obtain ⟨a,ha',pa⟩ := atRound_step hG he hl hd hx hr
    obtain ⟨b,hb',pb⟩ := atRound_step hG he hl hf hy hs
    obtain ⟨j,hj⟩ := h a b ha' hb'
    obtain ⟨r',hr',h₁⟩ := pa (A j) (ha j)
    obtain ⟨s',hs',h₂⟩ := pb (B j) (hb j)
    obtain ⟨g,hg⟩ := ih r' s' hr' hs'
    refine ⟨Fin.cons j g,fun u v hu hv => ?_⟩
    rw [Fin.sum_univ_succ,Nat.cast_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    linarith only [hg u v hu hv,h₁ u hu,h₂ v hv,
      mul_le_mul_of_nonneg_left hj hl.le]

end QuantumCommon
