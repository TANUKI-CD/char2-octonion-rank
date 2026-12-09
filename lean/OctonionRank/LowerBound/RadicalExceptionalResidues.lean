import OctonionRank.LowerBound.GaleOrthogonalCut

namespace OctonionRank

open scoped BigOperators

variable {F : Type*} [Field F] [Infinite F]

theorem zorn_radical_pure_group_residue
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (hL : L.card = 12)
    (p q z w : Vec 8 F) (hp : p ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hz0 : zornNorm z = 0) (hpz : zornPolar p z = 0)
    (hw : zornNorm w ≠ 0) (hW : activeLabels d w ⊆ L) (hQ : activeLabels d q ⊆ L)
    (hpzL : ∀ i ∉ L, dot (d.a i) p = 0 ∧ dot (d.a i) z = 0)
    (hNotAll : ∀ i ∈ L, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    (s t : F) [DecidableEq F]
    (g : (conicTermInput d L).range.dualAnnihilator) (f : (conicTermOutput d L).ker) :
    let A : Finset L := Finset.univ.filter fun i => dot (d.a i.1) p = 0 ∧ dot (d.a i.1) z = 0
    (∑ i ∈ A, (dot (d.a i.1) (s • p+t • q))⁻¹ * (f.1 i) * g.1 (Pi.single i 1)) = 0 := by
  classical
  dsimp only
  let A : Finset L := Finset.univ.filter fun i => dot (d.a i.1) p = 0 ∧ dot (d.a i.1) z = 0
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  have hA (i : L) : i ∈ A ↔ dot (d.a i.1) p = 0 ∧ dot (d.a i.1) z = 0 := by simp [A]
  have hWq (i : A) : dot (d.a i.1.1) q ≠ 0 := by
    have h := (hA i.1).mp i.2
    rcases hNotAll i.1.1 i.1.2 with he | he | he
    · exact (he h.1).elim
    · exact he
    · exact (he h.2).elim
  have hSupp : subspaceSupport d.a (zornTangentColumns p z).mulVecLin.range = L \ A.map j := by
    ext i
    constructor
    · intro hi
      have hiL : i ∈ L := by
        by_contra hn
        exact label_not_in_two_column_support d.a p z i (hpzL i hn).1 (hpzL i hn).2 hi
      refine Finset.mem_sdiff.mpr ⟨hiL,fun hm => ?_⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hm
      obtain ⟨hP,hZ⟩ := (hA a).mp ha
      exact label_not_in_two_column_support d.a p z a.1 hP hZ hi
    · rintro hi
      obtain ⟨hiL,hiA⟩ := Finset.mem_sdiff.mp hi
      have hx : dot (d.a i) p ≠ 0 ∨ dot (d.a i) z ≠ 0 := by
        by_contra! h
        exact hiA (Finset.mem_map.mpr ⟨⟨i,hiL⟩,(hA ⟨i,hiL⟩).mpr h,rfl⟩)
      apply (mem_subspaceSupport _ _ _).mpr
      rcases hx with h | h
      · refine ⟨p,⟨![1,0],?_⟩,h⟩
        change (zornTangentColumns p z).mulVec ![1,0] = p
        rw [nullPlaneColumns_mulVec]
        simp
      · refine ⟨z,⟨![0,1],?_⟩,h⟩
        change (zornTangentColumns p z).mulVec ![0,1] = z
        rw [nullPlaneColumns_mulVec]
        simp
  have hRes := zorn_reducible_group_gale_residue_zero d p z q w hp hSep hp0 hz0 hpz hw L A hL
    hW hQ hWq hSupp g f
  have hResidue : ∑ i : A, (dot (d.a i.1.1) q)⁻¹ * f.1 i.1 * g.1 (Pi.single i.1 1) = 0 := hRes
  change (∑ i ∈ A, (dot (d.a i.1) (s • p+t • q))⁻¹ * f.1 i * g.1 (Pi.single i 1)) = 0
  rw [← Finset.sum_coe_sort A]
  calc
    _ = t⁻¹ * ∑ i : A, (dot (d.a i.1.1) q)⁻¹ * f.1 i.1 * g.1 (Pi.single i.1 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : dot (d.a i.1.1) (s • p+t • q) = t * dot (d.a i.1.1) q := by
        change dotLinear (d.a i.1.1) (s • p+t • q) = _
        rw [map_add,map_smul,map_smul]
        change s * dot (d.a i.1.1) p + t * dot (d.a i.1.1) q = _
        rw [((hA i.1).mp i.2).1,mul_zero,zero_add]
      rw [he,mul_inv_rev]
      ring
    _ = 0 := by rw [hResidue,mul_zero]

theorem zorn_radical_exceptional_residue
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (hL : L.card = 12)
    (p q z w : Vec 8 F) (hp : p ≠ 0) (hq : q ≠ 0)
    (hSepP : ∀ s : F, z ≠ s • p) (hSepQ : ∀ s : F, z ≠ s • q)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hw : zornNorm w ≠ 0) (hW : activeLabels d w ⊆ L)
    (hOutside : ∀ i ∉ L, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNotAll : ∀ i ∈ L, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    (hPure : ∀ i ∈ L, dot (d.a i) z = 0 → dot (d.a i) p = 0 ∨ dot (d.a i) q = 0)
    (s t : F) [DecidableEq F]
    (g : (conicTermInput d L).range.dualAnnihilator) (f : (conicTermOutput d L).ker) :
    let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) z ≠ 0
    (∑ i ∈ Finset.univ \ S, (dot (d.a i.1) (s • p+t • q))⁻¹ * (f.1 i) * g.1 (Pi.single i 1)) = 0 := by
  classical
  dsimp only
  let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) z ≠ 0
  let A : Finset L := Finset.univ.filter fun i => dot (d.a i.1) p = 0 ∧ dot (d.a i.1) z = 0
  let B : Finset L := Finset.univ.filter fun i => dot (d.a i.1) q = 0 ∧ dot (d.a i.1) z = 0
  have hA (i : L) : i ∈ A ↔ dot (d.a i.1) p = 0 ∧ dot (d.a i.1) z = 0 := by simp [A]
  have hB (i : L) : i ∈ B ↔ dot (d.a i.1) q = 0 ∧ dot (d.a i.1) z = 0 := by simp [B]
  have hS (i : L) : i ∈ Finset.univ \ S ↔ dot (d.a i.1) z = 0 := by simp [S]
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    obtain ⟨hP,hZ⟩ := (hA i).mp ha
    have hQ := ((hB i).mp hb).1
    rcases hNotAll i.1 i.2 with h | h | h
    · exact h hP
    · exact h hQ
    · exact h hZ
  have hUnion : A ∪ B = Finset.univ \ S := by
    ext i
    rw [Finset.mem_union,hA,hB,hS]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h
      rcases hPure i.1 i.2 h with he | he
      · exact Or.inl ⟨he,h⟩
      · exact Or.inr ⟨he,h⟩
  have hInP : activeLabels d p ⊆ L := fun i hi => by
    by_contra hn
    exact (mem_activeLabels _ _ _).mp hi (hOutside i hn).1
  have hInQ : activeLabels d q ⊆ L := fun i hi => by
    by_contra hn
    exact (mem_activeLabels _ _ _).mp hi (hOutside i hn).2.1
  have h₁ := zorn_radical_pure_group_residue d L hL p q z w hp hSepP hp0 hz0 hpz hw hW hInQ
    (fun i hi => ⟨(hOutside i hi).1,(hOutside i hi).2.2⟩) hNotAll s t g f
  have h₂ := zorn_radical_pure_group_residue d L hL q p z w hq hSepQ hq0 hz0 hqz hw hW hInP
    (fun i hi => (hOutside i hi).2)
    (fun i hi => by rcases hNotAll i hi with h | h | h; exacts [Or.inr (Or.inl h),Or.inl h,Or.inr (Or.inr h)])
    t s g f
  change (∑ i ∈ A, (dot (d.a i.1) (s • p+t • q))⁻¹ * f.1 i * g.1 (Pi.single i 1)) = 0 at h₁
  change (∑ i ∈ B, (dot (d.a i.1) (t • q+s • p))⁻¹ * f.1 i * g.1 (Pi.single i 1)) = 0 at h₂
  rw [add_comm (t • q) (s • p)] at h₂
  change (∑ i ∈ Finset.univ \ S, (dot (d.a i.1) (s • p+t • q))⁻¹ * f.1 i * g.1 (Pi.single i 1)) = 0
  rw [← hUnion,Finset.sum_union hDis,h₁,h₂,zero_add]

end OctonionRank
