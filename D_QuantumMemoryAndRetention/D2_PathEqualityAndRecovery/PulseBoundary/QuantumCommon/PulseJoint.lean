import QuantumCommon.PulseWord

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


variable (X : ℝ → Matrix ι ι ℂ) (Y : ℝ → Matrix κ κ ℂ)

def pulseJoint := StarAlgebra.adjoin ℂ (Set.range (fun t => (X t,Y t)))

def pulseList (w : List (ℝ × Bool)) := (pulseWord X w,pulseWord Y w)

theorem pulse_list_append (u v : List (ℝ × Bool)) :
    pulseList X Y (u++v) = pulseList X Y u * pulseList X Y v := by
  induction u with
  | nil => simp [pulseList,pulseWord]
  | cons a u ih =>
    obtain ⟨t,b⟩ := a
    have h := congrArg Prod.fst ih
    have k := congrArg Prod.snd ih
    simp only [pulseList,Prod.fst_mul,Prod.snd_mul] at h k
    simp only [List.cons_append,pulseList,pulseWord,h,k,Prod.mk_mul_mk,Matrix.mul_assoc]

theorem pulse_list_star (w : List (ℝ × Bool)) :
    ∃ v, star (pulseList X Y w) = pulseList X Y v := by
  induction w with
  | nil => exact ⟨[],show star (1 : Matrix ι ι ℂ × Matrix κ κ ℂ) = 1 from star_one _⟩
  | cons a l ih =>
    obtain ⟨t,b⟩ := a
    obtain ⟨v,hv⟩ := ih
    refine ⟨v++[(t,!b)],?_⟩
    rw [pulse_list_append,← hv]
    cases b <;> apply Prod.ext <;> simp [pulseList,pulseWord,star_eq_conjTranspose]

set_option maxHeartbeats 1000000 in
theorem pulse_joint_span (Z) (hz : Z ∈ pulseJoint X Y) :
    Z ∈ Submodule.span ℂ (Set.range (pulseList X Y)) := by
  let S := Submodule.span ℂ (Set.range (pulseList X Y))
  have hw (w) : pulseList X Y w ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hone : (1 : Matrix ι ι ℂ × Matrix κ κ ℂ) ∈ S := hw []
  have hmul : ∀ P ∈ S, ∀ Q ∈ S, P * Q ∈ S := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨v,rfl⟩ := hP
      intro Q hQ
      induction hQ using Submodule.span_induction with
      | mem Q hQ =>
        obtain ⟨u,rfl⟩ := hQ
        rw [← pulse_list_append]; exact hw _
      | zero => rw [mul_zero];exact S.zero_mem
      | add _ _ _ _ ha hb => rw [mul_add];exact S.add_mem ha hb
      | smul c _ _ ha => rw [mul_smul_comm];exact S.smul_mem c ha
    | zero => intro Q _;rw [zero_mul];exact S.zero_mem
    | add _ _ _ _ ha hb =>
      intro Q hQ;rw [add_mul];exact S.add_mem (ha Q hQ) (hb Q hQ)
    | smul c _ _ ha =>
      intro Q hQ;rw [smul_mul_assoc];exact S.smul_mem c (ha Q hQ)
  unfold pulseJoint at hz
  induction hz using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨t,rfl⟩ := h
    simpa [pulseList,pulseWord] using hw [(t,false)]
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one];exact S.smul_mem c hone
  | add _ _ _ _ ha hb => exact S.add_mem ha hb
  | mul P Q _ _ ha hb => exact hmul P ha Q hb
  | star P hP ha =>
    clear hP
    induction ha using Submodule.span_induction with
    | mem P h =>
      obtain ⟨w,rfl⟩ := h
      obtain ⟨v,hv⟩ := pulse_list_star X Y w
      rw [hv];exact hw _
    | zero => rw [star_zero];exact S.zero_mem
    | add _ _ _ _ ha hb => rw [star_add];exact S.add_mem ha hb
    | smul c _ _ ha => rw [star_smul];exact S.smul_mem _ ha

theorem pulse_joint_trace
    (he : ∀ w, trace (ρ*pulseWord X w)=trace (σ*pulseWord Y w)) :
    ∀ V ∈ pulseJoint X Y, trace (ρ*V.1) = trace (σ*V.2) := by
  intro V hV
  have h := pulse_joint_span X Y V hV
  clear hV
  induction h using Submodule.span_induction with
  | mem V h =>
    obtain ⟨w,rfl⟩ := h
    exact he _
  | zero => simp
  | add _ _ _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,Matrix.mul_add,trace_add,ha,hb]
  | smul c _ _ ha => simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul,trace_smul,ha]

end QuantumCommon
