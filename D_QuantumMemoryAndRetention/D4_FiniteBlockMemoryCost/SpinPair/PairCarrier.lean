import PairSpread
import SpinLattice
noncomputable section
namespace SpinPair
open Matrix ContinuousLinearMap BlockDiagMemory Real Finset SpinGrouped SpinLattice QuantumCommon InnerProductSpace PairedTransfer
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix
set_option maxHeartbeats 1600000
variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   [Fintype I] [Fintype J] {U : I → E} {V : J → E}

def series (U : I → E) (F : I → ℝ) := ∑ i, (F i:ℂ) • U i

theorem inner_series (F : I → ℝ) (G : J → ℝ) (K : I → J → ℝ)
    (e : ∀ i j, ⟪U i,V j⟫_ℂ = (K i j:ℂ)) :
    ⟪series U F,series V G⟫_ℂ =
      ((∑ j, (∑ i, F i*K i j)*G j : ℝ) : ℂ) := by
  simp only [series,inner_sum,inner_smul_right,sum_inner,inner_smul_left,
    Complex.conj_ofReal,e,Complex.ofReal_sum,Complex.ofReal_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem series_energy (h : Orthonormal ℂ U) (F : I → ℝ) :
    ‖series U F‖^2 = ∑ i, (F i)^2 := by
  classical
  have e := inner_series F F (fun i j => if i = j then 1 else 0) (U:=U) (V:=U)
    (fun i j => by simpa [apply_ite] using (orthonormal_iff_ite.mp h i j))
  rw [inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  simpa [sq] using e

variable {n : ℕ} {p q c s μ ε : ℝ} {A : Spin n}

def region (p μ : ℝ) (A : Spin n) :=
  Submodule.span ℂ (Set.range fun i : {x : spinSpace n // μ ≤ weight p x} => vector A i.val)

theorem region_order (hp : 0 < p) (hp' : p < 1/2)
    (hA : Aᴴ * A = 1) :
    (μ:ℂ) • (region p μ A).starProjection ≤ operator (spinSpace n) (density p A) := by
  classical
  let g : {x : spinSpace n // μ ≤ weight p x} ↪ spinSpace n :=
    ⟨Subtype.val,Subtype.val_injective⟩
  change (μ:ℂ) • (Submodule.span ℂ (Set.range (vector A ∘ g))).starProjection ≤ _
  rw [BandMass.range_projection ((vector_orthonormal hA).comp g g.injective),smul_sum]
  apply le_trans _ (retained_le hp hp' g A)
  refine sum_le_sum fun i _ => ?_
  exact smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr i.property)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self _))

theorem region_series {f : I → spinSpace n} {x : I → ℝ}
    (h : ∀ i, x i ≠ 0 → μ ≤ weight p (f i)) :
    series (vector A ∘ f) x ∈ region p μ A := by
  unfold series
  apply Submodule.sum_mem
  intro i _
  by_cases z : x i = 0
  · simp [z]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f i,h i z⟩,rfl⟩)

structure Carrier (p q c s μ ε : ℝ) (n : ℕ) where
  left : Space (spinSpace n)
  right : Space (spinSpace n)
  z : ℝ
  mass : 1-ε ≤ z
  normL : ‖left‖ ≤ 1
  normR : ‖right‖ ≤ 1
  left_mem : left ∈ region p μ (1 : Spin n)
  right_mem : right ∈ region q μ (spinTurn c s n)
  cross : ⟪left,right⟫_ℂ = (z:ℂ)

theorem pack {f : I → spinSpace n} {g : J → spinSpace n} {T : ℝ} {x : I → ℝ} {y : J → ℝ}
    (hu : c^2+s^2=1) (hf : Function.Injective f) (hg : Function.Injective g)
    (ht : 0 < T) (h₁ : ∑ i, (x i)^2 = T) (h₂ : ∑ j, (y j)^2 ≤ T)
    (l : ∀ i, x i ≠ 0 → μ ≤ weight p (f i))
    (r : ∀ j, y j ≠ 0 → μ ≤ weight q (g j))
    (m : (1-ε)*T ≤ ∑ j, (y j)^2)
    (e : ⟪series (vector (1 : Spin n) ∘ f) x,series (vector (spinTurn c s n) ∘ g) y⟫_ℂ =
      ((∑ j, (y j)^2 : ℝ):ℂ)) :
    Nonempty (Carrier p q c s μ ε n) := by
  have nr {K : Type} [Fintype K] (A : Spin n) (hA : Aᴴ*A=1)
      (k : K → spinSpace n) (ik : Function.Injective k)
      (F : K → ℝ) (hF : ∑ i, (F i)^2 ≤ T) :
      ‖((√T:ℂ)⁻¹) • series (vector A ∘ k) F‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      inv_mul_le_iff₀ (sqrt_pos.mpr ht),mul_one]
    exact (Real.le_sqrt (norm_nonneg _) ht.le).mpr
      ((series_energy ((vector_orthonormal hA).comp k ik) F).trans_le hF)
  refine ⟨⟨_,_,(∑ j, (y j)^2)/T,(le_div_iff₀ ht).mpr m,nr _ (by simp) f hf x h₁.le,
    nr _ (spin_turn_unit n hu) g hg y h₂,Submodule.smul_mem _ _ (region_series l),
    Submodule.smul_mem _ _ (region_series r),?_⟩⟩
  rw [inner_smul_left,inner_smul_right,e,map_inv₀,Complex.conj_ofReal,← mul_assoc,
    ← mul_inv,← Complex.ofReal_mul,mul_self_sqrt ht.le,Complex.ofReal_div,div_eq_inv_mul]

end SpinPair
