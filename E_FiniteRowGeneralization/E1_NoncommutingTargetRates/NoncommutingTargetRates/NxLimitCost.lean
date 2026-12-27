import NxReturn

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates Filter
open scoped ENNReal Kronecker

variable {m n b a b₀ h c : ℕ} {r η C κ β ρ ε e d : ℝ}
    {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

theorem limit_cost (hβ : 0 < β) (hρ : 0 < ρ) (hC : 0 < C)
    (hd : 0 ≤ d) (hρ' : ρ*r*c ≤ β)
    (hcost : 2*β + C*r*d ≤ η/2)
    (hn : (2:ℝ)*h*b₀+C+1 ≤ (η/2)*n)
    (hm : (m:ℝ) ≤ r*n) (hb : (b:ℝ) ≤ ρ*m) (ha : (a:ℝ) ≤ C*(m*d+1)) :
    ((n+2*h*b₀+b*c+⌈β*n⌉₊+a:ℕ):ℝ) ≤ (1+η)*n := by
  have hb' : (b:ℝ)*c ≤ β*n := by
    calc
      _ ≤ (ρ*(r*n))*c :=
        mul_le_mul_of_nonneg_right
          (hb.trans (mul_le_mul_of_nonneg_left hm hρ.le)) (Nat.cast_nonneg _)
      _ = ρ*r*c*n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg _)
  have ht := return_count hβ.le hd hC.le hm hb' ha
  push_cast at ht ⊢
  linarith only [ht,hn,mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg n)]

theorem limit_scales (c : ℕ) (hr : 0 < r) (hη : 0 < η) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ β ρ ε : ℝ, 0 < β ∧ 0 < ρ ∧ 0 < ε ∧ ε < 1 ∧
      4*ε ≤ κ ∧ ρ*r*c ≤ β ∧ 2*β + C*r*(4*ε) ≤ η/2 := by
  let β := η/8
  let ρ := β/(r*((c:ℝ)+1))
  let ε := min (1/2) (min (κ/4) (η/(16*C*r)))
  have hb : 0 < β := by unfold β; positivity
  have hp : 0 < ρ := by unfold ρ; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hk : ε ≤ κ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht : ε ≤ η/(16*C*r) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β,ρ,ε,hb,hp,he,(min_le_left _ _).trans_lt (by norm_num),by linarith,?_,?_⟩
  · have hv : ρ*(r*((c:ℝ)+1)) = β := div_mul_cancel₀ _ (by positivity)
    linarith only [hv,mul_pos hp hr]
  have hv := (le_div_iff₀ (by positivity : 0 < 16*C*r)).mp ht
  unfold β
  linarith only [hv]

theorem limit_eventual (h b₀ c : ℕ) (hη : 0 < η) (hC : 0 < C)
    (hβ : 0 < β) (hρ : 0 < ρ) (hε : 0 < ε) (hρ' : ρ*r*c ≤ β)
    (hu : 2*β + C*r*(4*ε) ≤ η/2) (hr : 0 < r) :
      ∀ᶠ n : ℕ in atTop, ∀ {m b a : ℕ} {e : ℝ}, 0 ≤ e → e ≤ ε → (m:ℝ) ≤ r*n →
        (b:ℝ) ≤ ρ*m → (a:ℝ) ≤ C*(m*(2*e+2*ε)+1) →
        ((n+2*h*b₀+b*c+⌈β*n⌉₊+a:ℕ):ℝ) ≤ (1+η)*n := by
  filter_upwards [eventually_ge_atTop ⌈((2:ℝ)*h*b₀+C+1)/(η/2)⌉₊] with n hn
  have hn' := (div_le_iff₀' (show 0 < η/2 by positivity)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  intro m b a e he₀ he₁ hm hb ha
  have hd : 2*e+2*ε ≤ 4*ε := by linarith
  exact limit_cost hβ hρ hC (by positivity) hρ'
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (mul_pos hC hr).le)).trans hu)
    hn' hm hb ha

theorem limit_parameters (h b₀ c : ℕ) (hr : 0 < r) (hη : 0 < η) (hC : 0 < C)
    (hκ : 0 < κ) :
    ∃ β ρ ε : ℝ, 0 < β ∧ 0 < ρ ∧ 0 < ε ∧ ε < 1 ∧ 4*ε ≤ κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ {m b a : ℕ} {e : ℝ}, 0 ≤ e → e ≤ ε → (m:ℝ) ≤ r*n →
        (b:ℝ) ≤ ρ*m → (a:ℝ) ≤ C*(m*(2*e+2*ε)+1) →
        ((n+2*h*b₀+b*c+⌈β*n⌉₊+a:ℕ):ℝ) ≤ (1+η)*n := by
  obtain ⟨β,ρ,ε,hβ,hρ,hε,he,hk,hρ',hu⟩ := limit_scales c hr hη hC hκ
  exact ⟨β,ρ,ε,hβ,hρ,hε,he,hk,limit_eventual h b₀ c hη hC hβ hρ hε hρ' hu hr⟩

end NoncommutingTargetRates
