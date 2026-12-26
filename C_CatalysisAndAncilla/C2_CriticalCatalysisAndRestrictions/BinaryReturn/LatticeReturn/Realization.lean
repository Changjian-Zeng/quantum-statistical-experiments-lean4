import LatticeReturn.Delivery

noncomputable section
namespace LatticeReturn
open Real Filter Topology AuxiliaryRadius FlagCriteria.Radius QuantumCommon Matrix BlockDiagMemory
open scoped Kronecker

theorem exact_return {C D : Step} {J : ℝ} (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2))
    (b : ℝ) (hb : radius (C.variance 0) (D.variance 0) J / 2 < b) :
    ∃ r : ℝ, radius (C.variance 0) (D.variance 0) J < r ∧ r/2 < b ∧
      ∀ᶠ n : ℕ in atTop,
        let K := classicalRegister (weights r n)
        PairwiseAux K ∧ information K < b * √(n:ℝ) ∧
        ∃ Φ : CPTPMap ((Fin n → C.I) × Fin 2) ((Fin (n-(k-1)) → D.I) × Fin 2),
          ∀ i, Φ.apply (tensorPowerMat (C.diagonal i) n ⊗ₖ K i) =
            tensorPowerMat (D.diagonal i) (n-(k-1)) ⊗ₖ K i := by
  obtain ⟨r,hr,le,q⟩ := paired_upper h hj hs k hk level b hb
  exact ⟨r,hr,le,q.mono fun _ a => ⟨a.1.1,a.2,a.1.2⟩⟩

open Family

theorem concrete_family (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target k ∧
      Implemented C.diagonal base.diagonal (k-1) (target k) (1/2) (((k:ℝ)-1)*cost) ∧
      PairUpper C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) ∧
      (∀ (U : Type) [Fintype U] [DecidableEq U] (T : Fin 2 → Matrix U U ℂ),
        (∀ i, IsQuantumState (T i)) →
        PairUpper (fun i => C.diagonal i ⊗ₖ T i) (fun i => base.diagonal i ⊗ₖ T i)
          (k-1) (radius (target k) (1/2) cost)) := by
  obtain ⟨n,hn,hb,hw⟩ := wide_scale (target_pos k)
  let B := (2:ℕ)^n
  have be : (B:ℝ) = 2^n := by simp [B]
  obtain ⟨f,hf,mono,d,hd,der⟩ := cosh_ratio n hn
  rw [← be] at hb hw hf
  obtain ⟨a,ha,ha',var⟩ := choose_mix hw (target_lt hk)
  let C := spread B a hb ha ha'
  have c : Contact C base cost := contact_from_ratio hb ha ha' hf mono hd der
    (var.trans_lt (target_lt hk))
  have u : C.variance 0 = target k := (spread_var hb ha ha').trans var
  have e : log (sqrt (base.variance 0 / C.variance 0)) = cost*((k:ℝ)-1/2) := by
    rw [base_var,u,target_eq]
  refine ⟨B,a,hb,ha,ha',c,u,?_,?_,?_⟩
  · simpa only [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,base_var,u] using implemented c (k-1)
  · simpa only [base_var,u] using paired_upper c cost_pos cost_small k hk e
  · intro U _ _ T ht
    simpa only [base_var,u] using joint_upper c cost_pos cost_small k hk e T (fun i => (ht i).2)

end LatticeReturn
