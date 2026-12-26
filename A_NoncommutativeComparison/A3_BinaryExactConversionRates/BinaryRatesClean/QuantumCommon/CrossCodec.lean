import QuantumCommon.MaskNoise
import QuantumCommon.CrossWords
import QuantumCommon.CrossSplit
import QuantumCommon.EdgeRegionPair
import QuantumCommon.SingularPairBlock

noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 2400000

def crossPair (x y : ℝ) := binaryRows (crossLeft x) (crossRight y)

variable {x y p q : ℝ} {n m : ℕ}

theorem cross_codec (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    let W := fun i => tensorPowerMat (crossPair x y i) n
    Exact W (ternary (x^n) (y^n)) ∧ Exact (ternary (x^n) (y^n)) W := by
  let a := cross_wordProb ![x,1-x,0] n
  let b := cross_wordProb ![y,0,1-y] n
  let i₀ : Fin n → Fin 3 := fun _ => 0
  obtain ⟨ha,hb,sa,sb,hd,ex,ey⟩ := cross_word_data x y n hx.1 hx.2 hy.1 hy.2
  change a i₀ = x^n at ex
  change b i₀ = y^n at ey
  obtain ⟨⟨Φ,hΦx,hΦy⟩,⟨Ψ,hΨx,hΨy⟩⟩ := cross_split_equiv a b i₀ ha hb sa sb hd
    (ex.le.trans (pow_le_one₀ hx.1 hx.2)) (ey.le.trans (pow_le_one₀ hy.1 hy.2))
  have h₁ : tensorPowerMat (crossLeft x) n = diagonal (fun i => (a i : ℂ)) := by
    have h : ![(x:ℂ),1-x,0] = fun i => ((![x,1-x,0] i : ℝ) : ℂ) := by
      funext i
      fin_cases i <;> simp
    rw [crossLeft,h,cross_word_diag]
  have h₂ : tensorPowerMat (crossRight y) n = diagonal (fun i => (b i : ℂ)) := by
    have h : ![(y:ℂ),0,1-y] = fun i => ((![y,0,1-y] i : ℝ) : ℂ) := by
      funext i
      fin_cases i <;> simp
    rw [crossRight,h,cross_word_diag]
  rw [← h₁,ex] at hΦx hΨx
  rw [← h₂,ey] at hΦy hΨy
  refine ⟨⟨Φ,fun i => ?_⟩,⟨Ψ,fun i => ?_⟩⟩
  · fin_cases i
    · exact hΦx
    · exact hΦy
  · fin_cases i
    · exact hΨx
    · exact hΨy

theorem cross_build (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hx' : x^n ≤ p^m) (hy' : y^n ≤ q^m) :
    plainBlocks (crossPair x y) (crossPair p q) n m := by
  have up {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : r^k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hr.1 k,pow_le_one₀ hr.1 hr.2⟩
  exact exact_trans (cross_codec hx hy n).1
    (exact_trans (ternary_mono (up hx n) (up hy n) (up hp m) (up hq m) hx' hy')
      (cross_codec hp hq m).2)

theorem cross_block_law (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1) (n m : ℕ) :
    let X := crossPair x y
    let Y := crossPair p q
    (plainBlocks X Y n m ↔ x^n ≤ p^m ∧ y^n ≤ q^m) ∧
    (sharedBlocks X Y n m ↔ x^n ≤ p^m ∧ y^n ≤ q^m) := by
  have cl {t : ℝ} (h : t ∈ Set.Ioc (0:ℝ) 1) : t ∈ Set.Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  have f (h : sharedBlocks (crossPair x y) (crossPair p q) n m) :
      x^n ≤ p^m ∧ y^n ≤ q^m := by
    have hu := shared_profile_order_all (crossLeft_state (cl hx)) (crossRight_state (cl hy))
      (crossLeft_state (cl hp)) (crossRight_state (cl hq)) h
    obtain ⟨ex,ey⟩ := cross_endpoint hx hy
    obtain ⟨ep,eq⟩ := cross_endpoint hp hq
    have h₀ := hu 0 ⟨le_rfl,zero_le_one⟩
    have h₁ := hu 1 ⟨zero_le_one,le_rfl⟩
    rw [ex,ep] at h₀
    rw [ey,eq] at h₁
    exact ⟨h₀,h₁⟩
  have g := @cross_build x y p q n m (cl hx) (cl hy) (cl hp) (cl hq)
  exact ⟨⟨fun h => f (ordinary_shared h),fun h => g h.1 h.2⟩,
    ⟨f,fun h => ordinary_shared (g h.1 h.2)⟩⟩

end QuantumCommon
