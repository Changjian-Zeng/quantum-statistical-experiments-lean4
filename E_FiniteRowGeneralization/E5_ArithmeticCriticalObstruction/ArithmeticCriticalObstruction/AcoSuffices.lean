import AcoPower
import AcoLinks
import AcoCPlan

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {u v : ℝ} {n p q : ℕ}

theorem target_average (u v : ℝ) (r : Bool) (y : Word n) (a b : Bits n) :
    (∑ s : Finset (Fin n), ((if s ⊆ spots y then retention y s else 0 : ℝ) : ℂ) *
       (coeff u v r y a b * bitsFactor s a b)) = (scene u v n true r) (y,a) (y,b) := by
  rw [scene_value]
  simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,zero_mul,← sum_filter]
  have eq : univ.filter (fun s : Finset (Fin n) => s ⊆ spots y) = (spots y).powerset := by
    ext; simp
  rw [eq]
  have ext : (∏ i, chip (amp true (y i)) (a i) (b i)) =
      ∏ i, chip (if i ∈ spots y then gamma/2 else 0) (a i) (b i) := by simp [amp,spots]
  rw [ext,← retain_split,Finset.mul_sum]
  exact sum_congr rfl fun s _ => by unfold retention; ring

theorem source_edge (hu : 1 < u) (hv : 0 < v) {x y : Word n} {s : Finset (Fin n)}
    (he : weight (Real.log v / Real.log u) x = weight (Real.log v / Real.log u) y)
    (π : Equiv.Perm (Fin n)) (h : ∀ i ∈ s, x (π i) ≠ special)
    (r : Bool) (a b : Bits n) :
    (if mask s a = mask s b then (scene u v n false r)
      (x,permBits π a) (x,permBits π b) else 0) = coeff u v r y a b * bitsFactor s a b := by
  split
  next e =>
    rw [scene_value,perm_source x a b s π h e]
    simp only [coeff,stacked_perm hu hv he]
  next e => rw [mask_zero e,mul_zero]

theorem block_sufficient (hu : 1 < u) (hv : 0 < v)
    (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q)
    (he : (p:ℝ)/q = Real.log v/Real.log u) (hf : feasible p q n) :
    plainBlocks (src u v) (tgt u v) n n := by
  obtain ⟨w,hw,hs,hc,hp⟩ := coupling hq hlo hhi hf
  have hperm (x y : Word n) (s : Finset (Fin n)) :
      ∃ π : Equiv.Perm (Fin n), w x y s ≠ 0 → ∀ i ∈ s, x (π i) ≠ special := by
    by_cases e : w x y s = 0
    · exact ⟨Equiv.refl _,fun h => (h e).elim⟩
    obtain ⟨π,hπ⟩ := mask_perm (hp x y s e).2.2
    exact ⟨π,fun _ => hπ⟩
  choose π hπ using hperm
  have hroute : Exact (scene u v n false) (scene u v n true) := by
    refine exact_routing w (fun x y s => permBits (π x y s)) mask hw hs
      (scene_zero u v true) ?_
    intro r y a b
    rw [sum_comm,← target_average]
    refine sum_congr rfl fun s _ => ?_
    rw [← hc, Complex.ofReal_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases e : w x y s = 0
    · simp [e]
    have hl := (hp x y s e).1
    rw [he] at hl
    exact congrArg ((w x y s : ℂ) * ·) (source_edge hu hv hl (π x y s) (hπ x y s e) r a b)
  obtain ⟨Φ,hΦ⟩ := hroute
  refine ⟨relabel (bundle n).symm (bundle n).symm Φ,fun r => ?_⟩
  have g := relabel_apply (bundle n).symm (bundle n).symm Φ (scene u v n false r)
  rw [hΦ] at g
  simpa [scene,submatrix_submatrix,src,tgt] using g

end ArithmeticCriticalObstruction

