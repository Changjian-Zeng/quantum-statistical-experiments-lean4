import ScoreReduction

noncomputable section
namespace FlagOrder
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000
variable {R I O : Type} [Fintype R] [Fintype I] [DecidableEq I] [Fintype O]

def coordinates : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℝ where
  toFun A := Matrix.of fun i j => (A i j).re + (A i j).im
  map_add' := by
    intro A B
    ext i j
    simp
    ring
  map_smul' := by
    intro a A
    ext i j
    simp [Complex.real_smul,mul_add]

def recover : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℂ where
  toFun A := Matrix.of fun i j => ⟨(A i j+A j i)/2,(A i j-A j i)/2⟩
  map_add' := by
    intro A B
    ext i j
    apply Complex.ext <;> simp <;> ring
  map_smul' := by
    intro a A
    ext i j
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring

omit [Fintype I] [DecidableEq I] in
theorem recover_effect (A : Matrix O I ℂ) : recover (coordinates (Aᴴ * A)) = Aᴴ * A := by
  have h (i j : I) : (Aᴴ * A) j i = star ((Aᴴ * A) i j) := by
    exact congrArg (fun T => T j i) (show Aᴴ * A = (Aᴴ * A)ᴴ by simp)
  ext i j
  apply Complex.ext <;> simp only [recover,coordinates,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  · rw [h i j]
    simp
    ring
  rw [h i j]
  simp

abbrev Effect (I : Type) := Matrix I I ℝ × ℝ
def data (K : R → Matrix O I ℂ) (w : R → ℝ) (i : R) : Effect I :=
  (coordinates ((K i)ᴴ * K i), w i)

omit [DecidableEq I] in
theorem effect_size : Module.finrank ℝ (Effect I) = (Fintype.card I)^2+1 := by
  rw [Module.finrank_prod,Module.finrank_matrix]
  simp [pow_two]

omit [Fintype I] [DecidableEq I] in
theorem totals (K : R → Matrix O I ℂ) (w : R → ℝ) (s : Finset R) (a : R → ℝ)
    (e : ∑ i ∈ s, a i • data K w i = ∑ i, data K w i) :
    ∑ i ∈ s, a i • ((K i)ᴴ * K i) = ∑ i, (K i)ᴴ * K i ∧
    ∑ i ∈ s, a i * w i = ∑ i, w i := by
  constructor
  · have h := congrArg (fun x => recover x.1) e
    simpa only [Prod.fst_sum,Prod.smul_fst,data,map_sum,map_smul,recover_effect] using h
  simpa only [Prod.snd_sum,Prod.smul_snd,data,smul_eq_mul] using congrArg Prod.snd e

theorem preserve (K : R → Matrix O I ℂ) (tp : ∑ r, (K r)ᴴ * K r = 1) (w : R → ℝ) :
    ∃ S : Finset R, ∃ a : R → ℝ, (∀ r ∈ S, 0 ≤ a r) ∧
      (∑ r ∈ S, a r • ((K r)ᴴ * K r)) = 1 ∧ (∑ r ∈ S, a r * w r) = ∑ r, w r ∧
      S.card ≤ (Fintype.card I)^2+1 := by
  have P : Weak (Set.univ : Set ℝ) := ⟨Set.mem_univ _,fun _ _ => Set.mem_univ _,
    fun _ _ => Set.mem_univ _,fun _ => Or.inl (Set.mem_univ _)⟩
  obtain ⟨s,a,p,e,_,b⟩ := sparsify P (data K w) (fun _ => (0:ℝ)) (by intros;simp)
  obtain ⟨y,z⟩ := totals K w s a e
  exact ⟨s,a,p,y.trans tp,z,by rwa [effect_size] at b⟩
end FlagOrder