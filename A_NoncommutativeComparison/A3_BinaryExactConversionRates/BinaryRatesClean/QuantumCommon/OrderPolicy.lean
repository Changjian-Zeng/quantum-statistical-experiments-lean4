import QuantumCommon.OrderCycleGrid
import QuantumCommon.OrderSourceSharedAuto
import QuantumCommon.OrderIrrational

/-! Comparison of admissibility policies for one source family.
This does not identify the two policies on general experiments. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {r t : ℝ}

theorem positive_policy (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      sharedBlocks (crossPair x y) (binaryRows A B) n m := by
  refine ⟨?_,overlap_contains_shared⟩
  intro h
  rcases m.eq_zero_or_pos with e|hm
  · subst m
    have hs : BlockStable (plainBlocks (crossPair x y) (binaryRows A B)) := by
      apply plain_stable
      · intro i
        fin_cases i
        · exact (crossLeft_state ⟨hx.1.le,hx.2⟩).2
        · exact (crossRight_state ⟨hy.1.le,hy.2⟩).2
      · intro i
        fin_cases i
        · exact ha.2
        · exact hb.2
    exact ordinary_shared (hs.empty n)
  let t := (n:ℝ)*log (x/y)/m
  have he : (n:ℝ)*log (x/y)=m*t :=
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ)≠0)).symm
  have hg := (overlap_ray hx hy ha hb hm he).2.mp
    ((overlap_single_test hx hy ha hb hm he).mp h)
  obtain ⟨k,hk,hh⟩ := ((eventually_gt_atTop (0:ℕ)).and hg).exists
  exact cross_shared_cycle hx hy ha hb hk hh

theorem empty_common_input (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ)
    (hz : x^n = 0 ∨ y^n = 0) :
    plainBlocks (crossPair x y) (binaryRows A B) n m := by
  apply (ordinary_iff_order hx hy ha hb n m).mpr
  have helper {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
      {M : Sq I} (hp : IsQuantumState M) :
      (tpow M m - ((u^n:ℝ):ℂ) • tpow M m).PosSemidef := by
    have h := sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2 (n:=n))
    have g := (tpow_psd hp.1 m).smul (show (0:ℂ) ≤ ((1-u^n:ℝ):ℂ) by exact_mod_cast h)
    rwa [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul] at g
  rcases hz with e|e
  · exact ⟨tpow B m,⟨tpow_psd hb.1 m,by rw [tpow_trace,hb.2,one_pow]⟩,
      by simpa [e] using tpow_psd ha.1 m,helper hy hb⟩
  · exact ⟨tpow A m,⟨tpow_psd ha.1 m,by rw [tpow_trace,ha.2,one_pow]⟩,
      helper hx ha,by simpa [e] using tpow_psd hb.1 m⟩

theorem closed_policy (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      sharedBlocks (crossPair x y) (binaryRows A B) n m := by
  rcases n.eq_zero_or_pos with e|hn
  · subst n
    have e : (fun i => tensorPowerMat (crossPair x y i) 0) =
        (fun i => tensorPowerMat (crossPair 1 1 i) 0) := by
      funext i
      ext a b
      simp [tensorPowerMat_apply]
    have g := positive_policy (x:=1) (y:=1) ⟨zero_lt_one,le_rfl⟩ ⟨zero_lt_one,le_rfl⟩ ha hb 0 m
    have ew (i : Fin 2) := congrFun e i
    simpa only [overlapBlocks,sharedBlocks,fixedBlocks,ew] using g
  by_cases hz : x=0 ∨ y=0
  · have hz' : x^n=0 ∨ y^n=0 := hz.imp (fun h => by rw [h,zero_pow hn.ne'])
      (fun h => by rw [h,zero_pow hn.ne'])
    exact ⟨fun _ => ordinary_shared (empty_common_input hx hy ha hb n m hz'),overlap_contains_shared⟩
  push Not at hz
  exact positive_policy ⟨hx.1.lt_of_ne hz.1.symm,hx.2⟩ ⟨hy.1.lt_of_ne hz.2.symm,hy.2⟩ ha hb n m

theorem shared_irrational_phase (hr : 0 < r) (hir : Irrational r) :
    let p := (4/5:ℝ)^r
    let X := crossPair p p
    let Y := binaryRows criticalA criticalB
    (∀ i j : ℕ, 0 < i → (j:ℝ) ≤ r*i → sharedBlocks X Y i j) ∧
    (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K L : Sq κ),
      IsQuantumState K → IsQuantumState L → K*L ≠ 0 →
        ∀ᶠ i : ℕ in atTop, ¬ fixedBlocks X Y (binaryRows K L) i ⌊r*i⌋₊) := by
  intro p X Y
  have hp : p ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) r,(Real.rpow_lt_one (by norm_num) (by norm_num) hr).le⟩
  obtain ⟨h,g⟩ := irrational_phase hr hir
  exact ⟨fun i j hi e => (positive_policy hp hp criticalA_state criticalB_state i j).mp
    (h i j hi e),g⟩

end QuantumCommon
