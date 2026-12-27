import AcoModel
import AcoCRetention

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def mask (s : Finset (Fin n)) (a : Bits n) : Bits n :=
  fun i => if i ∈ s then false else a i

def piece (s : Finset (Fin n)) (a b : Bits n) (i : Fin n) (half : ℝ := 1/2) :=
  chip (if i ∈ s then half else 0) (a i) (b i)

def bitsFactor (s : Finset (Fin n)) (a b : Bits n) (half : ℝ := 1/2) := ∏ i, piece s a b i half

theorem mask_match (s : Finset (Fin n)) (a b : Bits n) :
    mask s a = mask s b ↔ ∀ i, i ∉ s → a i = b i := by
  constructor
  · intro h i hi
    simpa [mask,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ s <;> simp [mask,hi,h]

theorem mask_zero {s : Finset (Fin n)} {a b : Bits n} (e : mask s a ≠ mask s b) :
    bitsFactor s a b = 0 := by
  rw [Ne,mask_match] at e
  push Not at e
  obtain ⟨i,h,k⟩ := e
  exact prod_eq_zero (mem_univ i) (by simp [piece,h,chip,k])

theorem mask_perm {x : Word n} {s : Finset (Fin n)} (h : s.card ≤ free x) :
    ∃ π : Equiv.Perm (Fin n), ∀ i ∈ s, x (π i) ≠ special := by
  have le : s.card ≤ ((spots x)ᶜ).card := by
    simpa [free,card_compl] using h
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq le
  let f : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa using he.symm)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : ↥s => i.val)
    (fun i => (f i).val) Subtype.val_injective (Subtype.val_injective.comp f.injective)
  refine ⟨π,fun i hi => ?_⟩
  have a := hπ ⟨i,hi⟩
  change π i = _ at a
  rw [a]
  simpa [spots] using ht (f ⟨i,hi⟩).property

theorem retain_split (T : Finset (Fin n)) (a b : Bits n) :
    (∑ s ∈ T.powerset, (((gamma^s.card * (1-gamma)^(T.card-s.card)):ℝ):ℂ) *
      bitsFactor s a b) =
    ∏ i, chip (if i ∈ T then gamma/2 else 0) (a i) (b i) := by
  let f (i : Fin n) := (gamma:ℂ) * chip (1/2) (a i) (b i)
  let g (i : Fin n) := ((1-gamma:ℝ):ℂ) * chip 0 (a i) (b i)
  let z (i : Fin n) := chip 0 (a i) (b i)
  have e (i : Fin n) :
      chip (if i ∈ T then gamma/2 else 0) (a i) (b i) =
        if i ∈ T then f i + g i else z i := by
    by_cases h : i ∈ T <;> by_cases k : a i = b i <;> simp [h,k,chip,f,g,z]
    ring
  simp_rw [e]
  rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_add, sum_mul]
  apply sum_congr rfl
  intro s hs
  have sub := mem_powerset.mp hs
  have bits : bitsFactor s a b =
      (∏ i ∈ s, chip (1/2) (a i) (b i)) *
      (∏ i ∈ T \ s, z i) * ∏ i : Fin n with i ∉ T, z i := by
    rw [bitsFactor, ← prod_filter_mul_prod_filter_not (s := univ) (fun i => i ∈ T),
      filter_mem_eq_inter,univ_inter,← prod_sdiff sub,mul_comm (∏ i ∈ T \ s, piece s a b i)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · exact prod_congr rfl fun i hi => by simp [piece,hi]
    · exact prod_congr rfl fun i hi => by simp [piece,(mem_sdiff.mp hi).2,z]
    · exact prod_congr rfl fun i hi => by simp [piece,mt (@sub i) (mem_filter.mp hi).2,z]
  rw [bits]
  simp only [f,g,z,prod_mul_distrib,prod_const,card_sdiff_of_subset sub,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

end ArithmeticCriticalObstruction

