import QuantumCommon.SignedBase

/-! Characterization of the self-adjoint part of the span of compatible products. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]
  {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
  {K D : Matrix ο ι ℂ} {E : Matrix ι ι ℂ}

theorem Realized.mem_rowSpan (he : Realized X Y E) : E ∈ RowSpan X Y := by
  obtain ⟨p,K,hk,rfl⟩ := he
  apply Submodule.sum_mem
  intro t _
  exact Submodule.subset_span ⟨K t,K t,hk t,hk t,rfl⟩

theorem mixed_signed (hk : FitsRows X Y K) (hd : FitsRows X Y D) :
    ∃ P N, Realized X Y P ∧ Realized X Y N ∧
      P - N = Kᴴ * D + (Kᴴ * D)ᴴ := by
  refine ⟨_, _, (hk.add hd).realized, hk.realized.add hd.realized, ?_⟩
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  abel

theorem rowSpan_polarization (h : E ∈ RowSpan X Y) (z : ℂ) :
    ∃ P N, Realized X Y P ∧ Realized X Y N ∧ P - N = z • E + (z • E)ᴴ := by
  unfold RowSpan at h
  induction h using Submodule.span_induction generalizing z with
  | mem A hA =>
    obtain ⟨K,D,hk,hd,rfl⟩ := hA
    simpa only [Matrix.mul_smul] using mixed_signed hk (hd.smul z)
  | zero =>
    exact ⟨_,_,Realized.zero X Y,Realized.zero X Y,by simp⟩
  | add A B _ _ ha hb =>
    obtain ⟨P,N,hp,hn,he⟩ := ha z
    obtain ⟨Q,M,hq,hm,hf⟩ := hb z
    refine ⟨_,_,hp.add hq,hn.add hm,?_⟩
    rw [add_sub_add_comm, he, hf, smul_add, Matrix.conjTranspose_add]
    abel
  | smul a A _ ha =>
    rw [smul_smul]
    exact ha _

theorem rowSpan_hermitian_iff :
    E ∈ RowSpan X Y ∧ E.IsHermitian ↔
      ∃ P N, Realized X Y P ∧ Realized X Y N ∧ P - N = E := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨P,N,hp,hn,hpn⟩ := rowSpan_polarization h (1/2)
    refine ⟨P,N,hp,hn,hpn.trans ?_⟩
    rw [Matrix.conjTranspose_smul, he.eq, star_div₀, star_one, star_ofNat,
      ← add_smul, show (1/2:ℂ) + 1/2 = 1 by norm_num, one_smul]
  · rintro ⟨P,N,hp,hn,rfl⟩
    exact ⟨Submodule.sub_mem _ hp.mem_rowSpan hn.mem_rowSpan,
      hp.psd.isHermitian.sub hn.psd.isHermitian⟩

theorem rowSpan_signed [DecidableEq ι] (h : (1 : Matrix ι ι ℂ) ∈ RowSpan X Y) :
    ∃ P N, Realized X Y P ∧ Realized X Y N ∧ P - N = 1 :=
  rowSpan_hermitian_iff.mp ⟨h, Matrix.isHermitian_one⟩

end QuantumCommon
