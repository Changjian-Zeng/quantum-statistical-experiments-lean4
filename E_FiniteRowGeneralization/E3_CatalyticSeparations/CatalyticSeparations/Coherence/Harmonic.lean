import Coherence.Support
import Coherence.Blocks
namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {G T : Type} [Fintype G] [DecidableEq G] [Fintype T]

omit [Fintype G] [DecidableEq G] in
lemma psdSum {A : T → Sq G} (h : ∀ i, (A i).PosSemidef) :
    (∑ i, A i).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ => (h i).nonneg)

omit [Fintype G] [DecidableEq G] in
lemma splitZero {A : T → Sq G} (h : ∀ i, (A i).PosSemidef)
    (e : ∑ i, A i = 0) (t : T) : A t = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (h i).nonneg)).mp e t (Finset.mem_univ _)

lemma rootGram {A : Sq G} (p : A.PosSemidef) : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A p.nonneg]

lemma rootOther {A : Sq G} (p : A.PosSemidef) : CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A p.nonneg]

lemma zeroPair {A B : Sq G} (pa : A.PosSemidef) (pb : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  let R := CFC.sqrt B
  have e : R * Rᴴ = B := rootOther pb
  have z : Rᴴ * A * R = 0 := (pa.conjTranspose_mul_mul_same R).trace_eq_zero_iff.mp (by
    rw [trace_mul_cycle, e, trace_mul_comm, h])
  have g : CFC.sqrt A * R = 0 := conjTranspose_mul_self_eq_zero.mp (by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Rᴴ,rootGram pa,z])
  rw [← e, ← rootGram pa, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ R,g,
    Matrix.mul_zero,Matrix.zero_mul]

def dual (W : T → Sq G) : Sq G →ₗ[ℝ] Sq G where
  toFun a := ∑ t, W t * a * (W t)ᴴ
  map_add' a b := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' r a := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,
    RingHom.id_apply]

omit [DecidableEq G] in
lemma pairing (W : T → Sq G) (A B : Sq G) :
    (L W A * B).trace = (A * dual W B).trace := by
  change ((∑ t, (W t)ᴴ * A * W t) * B).trace =
    (A * ∑ t, W t * B * (W t)ᴴ).trace
  rw [Matrix.sum_mul,Matrix.mul_sum,trace_sum,trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (W t)ᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

theorem invariant [Nonempty G] (W : T → Sq G) (b : ℂ) (un : L W 1 = b • (1 : Sq G)) :
    ∃ ρ : Sq G, ρ.PosSemidef ∧ ρ ≠ 0 ∧ dual W ρ = b • ρ ∧
      ∀ σ : Sq G, σ.PosSemidef → dual W σ = b • σ →
        LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker σ.mulVecLin := by
  have pos (A : Sq G) (pa : A.PosSemidef) : (dual W A).PosSemidef :=
    psdSum (fun t => pa.mul_mul_conjTranspose_same (W t))
  have tr (A : Sq G) : (dual W A).trace = b * A.trace := by
    have h := pairing W 1 A
    rw [un,Matrix.smul_mul, Matrix.one_mul,trace_smul,smul_eq_mul,Matrix.one_mul] at h
    exact h.symm
  by_cases z : b = 0
  · refine ⟨1,PosSemidef.one,one_ne_zero,?_,?_⟩
    · rw [z,zero_smul]
      exact (pos 1 PosSemidef.one).trace_eq_zero_iff.mp (by rw [tr,z,zero_mul])
    · intro σ _ _
      rw [mulVecLin_one,LinearMap.ker_id]
      exact bot_le
  have pb : 0 ≤ b := by
    obtain ⟨i⟩ := ‹Nonempty G›
    have ps : (L W 1).PosSemidef := psdSum fun t =>
      (PosSemidef.one : (1 : Sq G).PosSemidef).conjTranspose_mul_mul_same (W t)
    rw [un] at ps
    have v : 0 ≤ (b • (1 : Sq G)) i i := ps.diag_nonneg
    simpa using v
  let F : Sq G →ₗ[ℝ] Sq G := b⁻¹ • dual W
  have ep (a : Sq G) : F a = a ↔ dual W a = b • a := by
    change b⁻¹ • dual W a = a ↔ _
    exact inv_smul_eq_iff₀ z
  obtain ⟨ρ, p,n,e,m⟩ := maximal F (fun a pa => (pos a pa).smul (inv_nonneg.mpr pb))
    (fun a => by
      change (b⁻¹ • dual W a).trace = _
      rw [trace_smul,tr,smul_eq_mul,inv_mul_cancel_left₀ z])
  exact ⟨ρ,p,n,(ep ρ).mp e,fun σ ps es => m σ ps ((ep σ).mpr es)⟩

lemma sameScale {W : T → Sq G} {ρ H : Sq G} {b c : ℂ}
    (p : ρ.PosSemidef) (n : ρ ≠ 0) (e : dual W ρ = b • ρ)
    (ph : H.PosDef) (fixH : L W H = c • H) : c = b := by
  have eq := pairing W H ρ
  rw [fixH,e,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at eq
  refine mul_right_cancel₀ ?_ eq
  intro z
  exact n (ph.isUnit.mul_right_inj.mp ((zeroPair ph.posSemidef p z).trans (Matrix.mul_zero _).symm))

lemma variance (W : T → Sq G) {H : Sq G} {b : ℂ}
    (un : L W 1 = b • (1 : Sq G)) (hh : H.IsHermitian) (fixH : L W H = b • H) :
    (∑ t, (H * W t - W t * H)ᴴ * (H * W t - W t * H)) = L W (H * H) - b • (H * H) := by
  have expand (t : T) :
      (H * W t - W t * H)ᴴ * (H * W t - W t * H) =
      (W t)ᴴ * (H*H) * W t - (W t)ᴴ * H * W t * H -
      H * ((W t)ᴴ * H * W t) + H * ((W t)ᴴ * 1 * W t) * H := by
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hh.eq]
    noncomm_ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum]
  change L W (H*H) - L W H * H - H * L W H + H * L W 1 * H = _
  simp only [un,fixH,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,sub_add_cancel]

theorem intertwine {W : T → Sq G} {ρ H : Sq G} {b : ℂ}
    (p : ρ.PosSemidef) (e : dual W ρ = b • ρ) (un : L W 1 = b • (1 : Sq G))
    (hh : H.IsHermitian) (fixH : L W H = b • H) :
    ∀ t, H * W t * ρ = W t * H * ρ := by
  let Z := fun t => H * W t - W t * H
  let S := ∑ t, (Z t)ᴴ * Z t
  have ps : S.PosSemidef := psdSum fun t => posSemidef_conjTranspose_mul_self (Z t)
  have tr : (S * ρ).trace = 0 := by
    rw [show S = _ from variance W un hh fixH, Matrix.sub_mul, trace_sub, pairing, e,
      Matrix.mul_smul, Matrix.smul_mul, sub_self]
  have z := zeroPair ps p tr
  have v : (∑ t, (Z t * ρ)ᴴ * (Z t * ρ)) = 0 := by
    have eq := congrArg (fun a => ρᴴ * a) z
    simpa only [S, conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc,
      Matrix.mul_zero] using eq
  intro t
  have q := conjTranspose_mul_self_eq_zero.mp
    (splitZero (fun j => posSemidef_conjTranspose_mul_self (Z j * ρ)) v t)
  exact sub_eq_zero.mp (by rw [← Matrix.sub_mul]; exact q)

omit [DecidableEq G] in
theorem carry {W : T → Sq G} {ρ H : Sq G} {b : ℂ}
    (p : ρ.PosSemidef) (e : dual W ρ = b • ρ) (hh : H.IsHermitian)
    (comm : ∀ t, H * W t * ρ = W t * H * ρ) :
    dual W (H * ρ * H) = b • (H * ρ * H) := by
  have each (t : T) : W t * (H * ρ * H) * (W t)ᴴ = H * (W t * ρ * (W t)ᴴ) * H := by
    have adj := congrArg Matrix.conjTranspose (comm t)
    simp only [conjTranspose_mul,hh.eq,p.isHermitian.eq,← Matrix.mul_assoc] at adj
    simp only [← Matrix.mul_assoc]
    rw [← comm t, Matrix.mul_assoc (H * W t) ρ H, Matrix.mul_assoc (H * W t),
        ← adj]
    simp only [Matrix.mul_assoc]
  change (∑ t, W t * (H * ρ * H) * (W t)ᴴ) = _
  simp only [each,← Matrix.sum_mul,← Matrix.mul_sum]
  change H * dual W ρ * H = _
  rw [e,Matrix.mul_smul,Matrix.smul_mul]

end CatSepAnchor
