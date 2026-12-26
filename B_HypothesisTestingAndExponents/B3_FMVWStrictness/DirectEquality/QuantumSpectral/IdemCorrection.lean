import QuantumSpectral.CharacterDisk
import QuantumSpectral.LocalRoot

/-! From uniform character approximation to a genuine idempotent, without a
semisimplicity or norm-one assumption. A clopen continuation replaces powers
or functional calculus in the radical. -/
noncomputable section
namespace QuantumSpectral.Interpolation
open WeakDual Filter Topology
open scoped Classical
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem unit_on_chars {v : A} (h : ∀ φ : characterSpace ℂ A, φ v = 1) : IsUnit v := by
  apply (spectrum.zero_notMem_iff ℂ).mp
  intro hv
  obtain ⟨φ,hφ⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hv
  exact one_ne_zero ((h φ).symm.trans hφ)

private theorem inverse_on_chars {v : A} (h : ∀ φ : characterSpace ℂ A, φ v = 1) :
    ∃ w : A, v*w=1 ∧ ∀ φ : characterSpace ℂ A, φ w = 1 := by
  obtain ⟨w, hw⟩ := (unit_on_chars h).exists_right_inv
  refine ⟨w,hw,fun φ => ?_⟩
  simpa only [map_mul, h φ, one_mul, map_one] using congrArg (fun x => φ x) hw

private theorem char_of_near_root {u y : A} (h : ∀ φ : characterSpace ℂ A, φ u = 1)
    (hy : y*y=u) (hd : ‖y - 1‖ < 1) : ∀ φ : characterSpace ℂ A, φ y = 1 := by
  intro φ
  have h1 : φ y * φ y = 1 := by rw [← map_mul,hy,h]
  rcases mul_self_eq_one_iff.mp h1 with hy | hy
  · exact hy
  · let z := (2:ℂ)⁻¹ • (1-y)
    have hz : ‖z‖ < 1 := by
      rw [show z = (2:ℂ)⁻¹ • (1-y) from rfl,norm_smul,norm_inv,
        Complex.norm_ofNat,norm_sub_rev]
      linarith
    have hunit : IsUnit (1-z) := (Units.oneSub z hz).isUnit
    have hn := (hunit.map (CharacterSpace.toAlgHom φ)).ne_zero
    apply False.elim
    apply hn
    change φ (1-z) = 0
    simp only [z, map_sub, map_one, map_smul, smul_eq_mul, hy]
    norm_num

/-- If all characters of u are 1, it has a square root with the same property. -/
theorem root_on_chars (u : A) (h : ∀ φ : characterSpace ℂ A, φ u = 1) :
    ∃ y : A, y*y=u ∧ ∀ φ : characterSpace ℂ A, φ y = 1 := by
  obtain ⟨δ,hδ,root⟩ := root_small A
  let p : ℂ → A := fun z => 1 + z • (u-1)
  have hp (z : ℂ) (φ : characterSpace ℂ A) : φ (p z) = 1 := by simp [p,h φ]
  let S : Set ℂ := {z | ∃ y : A, y*y=p z ∧ ∀ φ : characterSpace ℂ A, φ y = 1}
  have loc (z : ℂ) : ∀ᶠ w in 𝓝 z, (z ∈ S ↔ w ∈ S) := by
    obtain ⟨q,hq,hq'⟩ := inverse_on_chars (hp z)
    have hcont : Continuous (fun w => p w * q) :=
      (continuous_const.add (continuous_id.smul continuous_const)).mul continuous_const
    have he : ∀ᶠ w in 𝓝 z, ‖p w * q - 1‖ < δ := by
      have hl : Tendsto (fun w => p w * q) (𝓝 z) (𝓝 (1:A)) := by
        simpa only [hq] using hcont.continuousAt (x:=z) |>.tendsto
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hl δ hδ
    filter_upwards [he] with w hw
    obtain ⟨r,hr,hd⟩ := root _ hw
    have hr' := char_of_near_root (fun φ => by rw [map_mul,hp,hq',one_mul]) hr hd
    have hpw : p z * (r*r) = p w := by
      rw [hr, mul_left_comm, hq, mul_one]
    constructor
    · rintro ⟨y,hy,hy'⟩
      refine ⟨y*r, ?_, fun φ => by rw [map_mul,hy',hr',one_mul]⟩
      rw [mul_mul_mul_comm,hy,hpw]
    · rintro ⟨y,hy,hy'⟩
      obtain ⟨s,hs,hs'⟩ := inverse_on_chars hr'
      refine ⟨y*s, ?_, fun φ => by rw [map_mul,hy',hs',one_mul]⟩
      rw [mul_mul_mul_comm,hy,← hpw,mul_assoc,mul_mul_mul_comm r r s s,hs,one_mul,mul_one]
  have hc : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_iff_mem_nhds.mpr ?_⟩
    · intro z hz
      filter_upwards [loc z] with w hw
      exact fun hn => hz (hw.mpr hn)
    · intro z hz
      filter_upwards [loc z] with w hw
      exact hw.mp hz
  have hz : (0:ℂ) ∈ S := ⟨1, by simp [p], fun φ => map_one φ⟩
  have h1 : (1:ℂ) ∈ S := hc.eq_univ ⟨0,hz⟩ ▸ Set.mem_univ _
  change ∃ y : A, y*y=p 1 ∧ ∀ φ : characterSpace ℂ A, φ y = 1 at h1
  simpa [p] using h1

theorem idem_of_approx (U : Set (characterSpace ℂ A))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ a : A, ∀ φ : characterSpace ℂ A,
      ‖φ a - (if φ ∈ U then 0 else 1 : ℂ)‖ < ε) :
    ∃ b : A, IsIdempotentElem b ∧ (∀ φ ∈ U, φ b = 0) ∧
      ∀ φ : characterSpace ℂ A, φ ∉ U → φ b = 1 := by
  obtain ⟨a,ha⟩ := ha (1/4) (by norm_num)
  have sm (φ : characterSpace ℂ A) (h : φ ∈ U) : ‖φ (2*a)‖ < 1 := by
    have h' := ha φ
    rw [ite_eq_left h, sub_zero] at h'
    rw [map_mul,map_ofNat,norm_mul,Complex.norm_ofNat]
    linarith
  have lg (φ : characterSpace ℂ A) (h : φ ∉ U) : 1 < ‖φ (2*a)‖ := by
    have h' := ha φ
    rw [ite_eq_right h, norm_sub_rev] at h'
    have l := norm_sub_norm_le (1:ℂ) (φ a)
    rw [norm_one] at l
    rw [map_mul,map_ofNat,norm_mul,Complex.norm_ofNat]
    linarith
  obtain ⟨b,h0,h1⟩ := QuantumSpectral.disk_interpolation A U (2*a) sm lg
  let c := 2*b-1
  have hc (φ : characterSpace ℂ A) : φ (c*c) = 1 := by
    by_cases h : φ ∈ U
    · simp [c,h0 φ h]
    · simp only [c,map_mul,map_sub,map_ofNat,map_one,h1 φ h]
      norm_num
  obtain ⟨y,hy,hy'⟩ := root_on_chars _ hc
  obtain ⟨s,hs,hs'⟩ := inverse_on_chars hy'
  have hx : c*s*(c*s) = 1 := by rw [mul_mul_mul_comm,← hy,mul_mul_mul_comm y y s s,hs,one_mul]
  let t := algebraMap ℂ A ((2:ℂ)⁻¹)
  have ht : 2*t=1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℂ A) (mul_inv_cancel₀ (show (2:ℂ) ≠ 0 by norm_num))
  refine ⟨t * (1+c*s),?_,?_,?_⟩
  · change t*(1+c*s)*(t*(1+c*s)) = t*(1+c*s)
    linear_combination t^2*hx + t*(1+c*s)*ht
  · intro φ h
    simp [c,h0 φ h,hs' φ]
  · intro φ h
    simp only [c,map_mul,map_add,map_sub,map_one,map_ofNat,hs' φ,h1 φ h]
    have he := congrArg (fun a => φ a) ht
    simp only [map_mul,map_one,map_ofNat] at he
    linear_combination he

end QuantumSpectral.Interpolation
