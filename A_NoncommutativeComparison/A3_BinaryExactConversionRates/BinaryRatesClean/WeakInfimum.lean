import MixAmplify

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped ENNReal

theorem weak_rate_inner {F : ℕ → ℕ → Prop} (s : BlockStable F) :
    1 ≤ CatalystCenterPetz.asymptoticRateOf F ↔
      ∀ r : ℝ, 0 ≤ r → r < 1 → EventuallyFloor F r := by
  rw [rate_eq_floor s]
  constructor
  · intro b r _ hr
    by_contra bad
    apply (ENNReal.ofReal_lt_one.mpr hr).not_ge
    refine b.trans (sSup_le ?_)
    rintro _ ⟨a,⟨_,N,t⟩,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra! h
    exact bad ⟨N,fun n hn => s.down (t n hn)
      (Nat.floor_mono (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg n)))⟩
  · intro h
    let v := sSup (ENNReal.ofReal '' eventualRates F)
    change 1 ≤ v
    by_cases top : v = ⊤
    · rw [top]; exact le_top
    have b : 1 ≤ v.toReal := by
      by_contra! l
      obtain ⟨r,p,q⟩ := exists_between l
      have a : 0 ≤ r := ENNReal.toReal_nonneg.trans p.le
      have t : ENNReal.ofReal r ≤ v := le_sSup ⟨r,⟨a,h r a q⟩,rfl⟩
      exact p.not_ge ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (t.trans_eq (ENNReal.ofReal_toReal top).symm))
    simpa only [ENNReal.ofReal_one,ENNReal.ofReal_toReal top] using ENNReal.ofReal_le_ofReal b

theorem weak_rate_gt {F : ℕ → ℕ → Prop} (s : BlockStable F) :
    1 < CatalystCenterPetz.asymptoticRateOf F ↔
      ∃ r : ℝ, 1 < r ∧ EventuallyFloor F r := by
  rw [rate_eq_floor s]
  constructor
  · intro b
    by_contra bad
    apply b.not_ge
    apply sSup_le
    rintro _ ⟨r,⟨_,h⟩,rfl⟩
    have l : r ≤ 1 := le_of_not_gt fun p => bad ⟨r,p,h⟩
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal l
  · rintro ⟨r,p,h⟩
    have a := zero_le_one.trans p.le
    have l : 1 < ENNReal.ofReal r := by
      by_contra! q
      exact p.not_ge ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        (q.trans_eq ENNReal.ofReal_one.symm))
    exact l.trans_le (le_sSup ⟨r,⟨a,h⟩,rfl⟩)

variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {ρ σ : Sq G} {Z : Fin 2 → Sq I}

theorem weak_inf_iff (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) :
    (1 ≤ ⨅ d : Set.Ioo (0:ℝ) 1,
      CatalystCenterPetz.asymptoticRateOf (plainBlocks Z (mixedTarget ρ σ d.val))) ↔
      innerUnit Z ρ σ := by
  rw [le_iInf_iff]
  have s (d : Set.Ioo (0:ℝ) 1) :=
    plain_stable Z (mixedTarget ρ σ d.val) (fun i => (hz i).2)
      (fun i => (mixed_state hr hs d.property i).2)
  exact ⟨fun h d hd => (weak_rate_inner (s ⟨d,hd⟩)).mp (h ⟨d,hd⟩),
    fun h d => (weak_rate_inner (s d)).mpr (h d d.property)⟩

theorem weak_gt_iff (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) :
    (∀ d : Set.Ioo (0:ℝ) 1,
      1 < CatalystCenterPetz.asymptoticRateOf (plainBlocks Z (mixedTarget ρ σ d.val))) ↔
      aboveUnit Z ρ σ := by
  have s (d : Set.Ioo (0:ℝ) 1) :=
    plain_stable Z (mixedTarget ρ σ d.val) (fun i => (hz i).2)
      (fun i => (mixed_state hr hs d.property i).2)
  exact ⟨fun h d hd => (weak_rate_gt (s ⟨d,hd⟩)).mp (h ⟨d,hd⟩),
    fun h d => (weak_rate_gt (s d)).mpr (h d d.property)⟩

end ArcRates
#print axioms ArcRates.weak_rate_inner
#print axioms ArcRates.weak_rate_gt
#print axioms ArcRates.weak_inf_iff
#print axioms ArcRates.weak_gt_iff
