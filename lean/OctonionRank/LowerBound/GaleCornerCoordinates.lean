import OctonionRank.LowerBound.TermFrameMatrices
import OctonionRank.LowerBound.GaleOrthogonalCut

namespace OctonionRank

open Matrix
open scoped BigOperators

variable {F ι m n : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem gale_corner_weighted_sum_of_pairing
    (B : Matrix ι m F) (C : Matrix m ι F)
    (I : Matrix ι (m ⊕ n) F) (I' : Matrix (m ⊕ n) ι F)
    (O : Matrix (m ⊕ n) ι F) (O' : Matrix ι (m ⊕ n) F)
    (hI : I'*I = 1) (hO : O*O' = 1)
    (hB : ∀ i j, I i (Sum.inl j) = B i j) (hC : ∀ i j, O (Sum.inl i) j = C i j)
    (S : Finset ι) (b : ι → F)
    (hPair : ∀ (g : B.mulVecLin.range.dualAnnihilator) (f : C.mulVecLin.ker),
      ∑ i ∈ S, (b i)⁻¹ * f.1 i * g.1 (Pi.single i 1) = 0) :
    ∑ i ∈ S, (b i)⁻¹ • Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)) = 0 := by
  classical
  have hBI : B = I.submatrix id Sum.inl := by
    ext i j
    exact (hB i j).symm
  have hCO : C = O.submatrix Sum.inl id := by
    ext i j
    exact (hC i j).symm
  have hIB : I'*B = (1 : Matrix (m ⊕ n) (m ⊕ n) F).submatrix id Sum.inl := by
    have h := Matrix.submatrix_mul I' I id (id : ι → ι) (Sum.inl : m → m ⊕ n) Function.bijective_id
    rw [Matrix.submatrix_id_id,hI] at h
    exact hBI ▸ h.symm
  have hCO' : C*O' = (1 : Matrix (m ⊕ n) (m ⊕ n) F).submatrix Sum.inl id := by
    have h := Matrix.submatrix_mul O O' (Sum.inl : m → m ⊕ n) (id : ι → ι) id Function.bijective_id
    rw [Matrix.submatrix_id_id,hO] at h
    exact hCO ▸ h.symm
  apply Matrix.ext
  intro j k
  let g₀ : Module.Dual F (ι → F) := (LinearMap.proj (Sum.inr j)).comp I'.mulVecLin
  have hg : g₀ ∈ B.mulVecLin.range.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨v,rfl⟩
    change I'.mulVecLin (B.mulVecLin v) (Sum.inr j) = 0
    rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,hIB]
    change ∑ i, (1 : Matrix (m ⊕ n) (m ⊕ n) F) (Sum.inr j) (Sum.inl i) * v i = 0
    simp
  let g : B.mulVecLin.range.dualAnnihilator := ⟨g₀,hg⟩
  let f₀ := O'.mulVecLin (Pi.single (Sum.inr k) 1)
  have hf : f₀ ∈ C.mulVecLin.ker := by
    change C.mulVecLin (O'.mulVecLin (Pi.single (Sum.inr k) 1)) = 0
    rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,hCO']
    funext i
    change ((1 : Matrix (m ⊕ n) (m ⊕ n) F).submatrix Sum.inl id *ᵥ Pi.single (Sum.inr k) 1) i = 0
    rw [Matrix.mulVec_single_one]
    simp [Matrix.col]
  let f : C.mulVecLin.ker := ⟨f₀,hf⟩
  have hg' (i : ι) : g.1 (Pi.single i 1) = I' (Sum.inr j) i :=
    congrFun (Matrix.mulVec_single_one I' i) (Sum.inr j)
  have hf' (i : ι) : f.1 i = O' i (Sum.inr k) := congrFun (Matrix.mulVec_single_one O' (Sum.inr k)) i
  have h := hPair g f
  simp only [hg',hf'] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,Matrix.of_apply,Matrix.zero_apply,smul_eq_mul]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end OctonionRank
