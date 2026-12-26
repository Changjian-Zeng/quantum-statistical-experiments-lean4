import QuantumSpectral.UniformLimit

/-! A fixed pair captures every strict lower exponential bound at all large lengths. -/
namespace QuantumSpectral
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S T : Set (Space m)}
  (ks : IsCompact S) (kt : IsCompact T) (ns : S.Nonempty) (nt : T.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (ht : ∀ Y ∈ T, Y.PosSemidef) (d r : ℝ)
include ks kt ns nt hs ht

theorem uniform_witness_psd (x : S) (y : T) {l : ℝ}
    (hpair : Tendsto (fun n : ℕ => (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ)))
      atTop (𝓝 l))
    (hfamily : Tendsto (fun n : ℕ => (blockLoss S T d r n)^(1/(n:ℝ)))
      atTop (𝓝 l)) :
    (∀ a : ℝ, 0 < a → a < l → ∀ᶠ n : ℕ in atTop,
      a^n ≤ blockLoss {x.val} {y.val} d r n ∧
        blockLoss {x.val} {y.val} d r n ≤ blockLoss S T d r n) ∧
    (∀ b : ℝ, l < b → ∀ᶠ n : ℕ in atTop, blockLoss S T d r n ≤ b^n) := by
  constructor
  · intro a ha hl
    filter_upwards [hpair.eventually_const_le hl,eventually_gt_atTop (0:ℕ)] with n h hn
    have nn := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
      (singleton_nonempty x.val) (singleton_nonempty y.val) (by simpa using hs x.val x.property)
      (by simpa using ht y.val y.property) d r n
    have p := pow_le_pow_left₀ ha.le h n
    rw [one_div,Real.rpow_inv_natCast_pow nn hn.ne'] at p
    exact ⟨p,blockLoss_pair_le_psd ks kt ns nt hs ht d r x y n⟩
  · intro b hb
    filter_upwards [hfamily.eventually_le_const hb,eventually_gt_atTop (0:ℕ)] with n h hn
    have nn := blockLoss_nonneg_psd ks kt ns nt hs ht d r n
    have p := pow_le_pow_left₀ (Real.rpow_nonneg nn _) h n
    rw [one_div,Real.rpow_inv_natCast_pow nn hn.ne'] at p
    exact p

theorem uniform_zero_psd (v : ↥S → ↥T → ℝ)
    (hv : ∀ x y, 0 ≤ v x y)
    (hlim : ∀ x y, Tendsto (fun n : ℕ => (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ)))
      atTop (𝓝 (v x y)))
    {C : ℝ} {D : ℕ}
    (hcover : ∀ n : ℕ, 0 < n → ∃ x y,
      blockLoss S T d r n ≤ C * ((n:ℝ)+1)^D * (v x y)^n)
    (hz : (⨆ x, ⨆ y, v x y) = 0)
    (n : ℕ) (hn : 0 < n) :
    blockLoss S T d r n = 0 := by
  obtain ⟨x,y,upper⟩ := hcover n hn
  have h := pair_root_le_sup_psd ks kt ns nt hs ht d r v hlim x y
  have eq := le_antisymm (h.trans_eq hz) (hv x y)
  rw [eq,zero_pow hn.ne',mul_zero] at upper
  exact le_antisymm upper (blockLoss_nonneg_psd ks kt ns nt hs ht d r n)

omit ks kt ns nt hs ht in
theorem blockLoss_empty_size {U V : Set (Space 0)} (nu : U.Nonempty) (nv : V.Nonempty)
    (d r : ℝ) (n : ℕ) (hn : 0 < n) :
    blockLoss U V d r n = 0 := by
  unfold blockLoss
  have hA : (blockRows U d n).Nonempty := nu.image _
  have hB : (blockRows V r n).Nonempty := nv.image _
  revert hA hB
  generalize blockRows U d n = A
  generalize blockRows V r n = B
  revert A B
  rw [zero_pow hn.ne']
  intro A B hA hB
  have h : IsLeast {c | Allows A B c} 0 := by
    constructor
    · refine ⟨0,⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩,?_⟩
      intro X _ Y _
      simp [risk,Matrix.trace]
    · rintro c ⟨E,_,he⟩
      obtain ⟨X,hX⟩ := hA
      obtain ⟨Y,hY⟩ := hB
      simpa [risk,Matrix.trace] using he _ hX _ hY
  exact h.csInf_eq

end QuantumSpectral

#print axioms QuantumSpectral.uniform_witness_psd
#print axioms QuantumSpectral.uniform_zero_psd
#print axioms QuantumSpectral.blockLoss_empty_size
