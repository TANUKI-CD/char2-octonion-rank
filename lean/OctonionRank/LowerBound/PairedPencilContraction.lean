import OctonionRank.LowerBound.OppositeImageRanks
import OctonionRank.LowerBound.SubspaceSupport
import OctonionRank.LowerBound.NullPencilGeometry

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

abbrev zornPolarComplement (W : Submodule F (Vec 8 F)) : Submodule F (Vec 8 F) :=
  (zornPolarForm (R := F)).orthogonal W

theorem zorn_polar_complement_dimension (W : Submodule F (Vec 8 F)) :
    finrank F (zornPolarComplement W) + finrank F W = 8 := by
  rw [zornPolarComplement,LinearMap.BilinForm.finrank_orthogonal
    zornPolarForm_nondegenerate,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have h := Submodule.finrank_le W
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

theorem zorn_range_image_totally_singular_of_null_left (p : Vec 8 F) (hp : zornNorm p = 0) :
    TotallySingular (zornLeft p).range := by
  rintro _ ⟨t,rfl⟩
  change zornNorm (zorn p t) = 0
  rw [zornNorm_mul,hp,zero_mul]

theorem zorn_polar_complement_annihilates_full_null_image
    (L : Vec 8 F →ₗ[F] Vec 8 F) (hL : finrank F L.range = 4)
    (hNull : TotallySingular L.range) (B C : Submodule F (Vec 8 F))
    (hB : finrank F B = 6) (hC : finrank F C = 6)
    (h : ∀ y ∈ B, ∀ z ∈ C, zornPolar (L y) z = 0) :
    ∀ z ∈ zornPolarComplement C, ∀ y, zornPolar (L y) z = 0 := by
  let f := L.domRestrict B
  have hKer : finrank F f.ker ≤ 4 := by
    have hd := L.finrank_range_add_finrank_ker
    rw [hL,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    let I : f.ker →ₗ[F] L.ker := {
      toFun x := ⟨x.1.1,x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    have hi : Function.Injective I := fun _ _ he =>
      Subtype.ext (Subtype.ext (congrArg (fun v : L.ker => v.1) he))
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    omega
  have hDim := f.finrank_range_add_finrank_ker
  change finrank F f.range + finrank F f.ker = finrank F B at hDim
  have hd := zorn_polar_complement_dimension C
  have hEq : zornPolarComplement C = f.range := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,rfl⟩
      intro z hz
      change zornPolar z (L y.1) = 0
      rw [zornPolar_symm]
      exact h y.1 y.2 z hz
    · omega
  intro z hz y
  rw [hEq] at hz
  obtain ⟨t,rfl⟩ := hz
  have hy : L y ∈ L.range := LinearMap.mem_range_self _ _
  have ht : L t.1 ∈ L.range := LinearMap.mem_range_self _ _
  have hz := zornNorm_polar (L y) (L t.1)
  rw [hNull _ (L.range.add_mem hy ht),hNull _ hy,hNull _ ht] at hz
  change zornPolar (L y) (L t.1) = 0
  simpa using hz.symm

theorem zorn_plane_has_independent_vectors (P : Submodule F (Vec 8 F))
    (hP : finrank F P = 2) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ 0 ∧ (∀ s : F, q ≠ s • p) := by
  let b := Module.finBasisOfFinrankEq F P hP
  have hLI := b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  let p : Vec 8 F := (b 0 : P).1
  let q : Vec 8 F := (b 1 : P).1
  refine ⟨p,(b 0).2,q,(b 1).2,hLI.ne_zero 0,?_⟩
  intro s hs
  have he := Fintype.linearIndependent_iff.mp hLI (![(-s),1] : Fin 2 → F) (by
    rw [Fin.sum_univ_two]
    change (-s) • p + (1 : F) • q = 0
    rw [one_smul,hs,neg_smul,neg_add_cancel]) (1 : Fin 2)
  exact one_ne_zero he

theorem zorn_plane_members_polar_zero {P : Submodule F (Vec 8 F)}
    (hP : TotallySingular P) {p q : Vec 8 F} (hp : p ∈ P) (hq : q ∈ P) :
    zornPolar p q = 0 := by
  have h := zornNorm_polar p q
  rw [hP _ (P.add_mem hp hq),hP _ hp,hP _ hq] at h
  simpa using h.symm

theorem zorn_polar_right_adjoint (x y z : Vec 8 F) :
    zornPolar (zorn x y) z = zornPolar x (zorn z (zornConjugate y)) := by
  simp [zorn,zornConjugate,zornPolar]
  ring

set_option maxHeartbeats 900000 in
theorem zorn_paired_pencil_vanishing_forces_zero_contraction [Infinite F]
    (P Y Z A B C : Submodule F (Vec 8 F))
    (hP : finrank F P = 2) (hY : finrank F Y = 2)
    (hPN : TotallySingular P) (hYN : TotallySingular Y) (hZN : TotallySingular Z)
    (hA : finrank F A = 6) (hB : finrank F B = 6) (hC : finrank F C = 6)
    (hPBC : ∀ p ∈ P, ∀ b ∈ B, ∀ c ∈ C, zornPolar (zorn p b) c = 0)
    (hAYC : ∀ a ∈ A, ∀ y ∈ Y, ∀ c ∈ C, zornPolar (zorn a y) c = 0)
    (hABZ : ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ Z, zornPolar (zorn a b) z = 0) :
    ∀ x, ∀ y ∈ Y, ∀ z ∈ Z, zornPolar (zorn x y) z = 0 := by
  let U := zornPolarComplement B
  let W := zornPolarComplement C
  have hU : finrank F U = 2 := by
    have h := zorn_polar_complement_dimension B
    change finrank F U + finrank F B = 8 at h
    omega
  have hW : finrank F W = 2 := by
    have h := zorn_polar_complement_dimension C
    change finrank F W + finrank F C = 8 at h
    omega
  have hPC (p : Vec 8 F) (hp : p ∈ P) (hp0 : p ≠ 0) :
      ∀ w ∈ W, ∀ v, zornPolar (zorn p v) w = 0 :=
    zorn_polar_complement_annihilates_full_null_image (zornLeft p) (zornLeft_four_at_null hp0 (hPN p hp))
      (zorn_range_image_totally_singular_of_null_left p (hPN p hp)) B C hB hC (hPBC p hp)
  have hPB (p : Vec 8 F) (hp : p ∈ P) (hp0 : p ≠ 0) : ∀ u ∈ U, zorn p u = 0 := by
    have hpn := (zornNorm_conjugate p).trans (hPN p hp)
    have h := zorn_polar_complement_annihilates_full_null_image (zornLeft (zornConjugate p))
      (zornLeft_four_at_null (zornConjugate_ne_zero hp0) hpn)
      (zorn_range_image_totally_singular_of_null_left _ hpn) C B hC hB (fun c hc b hb => by
        change zornPolar (zorn (zornConjugate p) c) b = 0
        rw [zornPolar_symm,← zorn_polar_adjoint]
        exact hPBC p hp b hb c hc)
    intro u hu
    apply zornPolarForm_nondegenerate.1
    intro v
    change zornPolar (zorn p u) v = 0
    rw [zorn_polar_adjoint,zornPolar_symm]
    exact h u hu v
  obtain ⟨p,hp,q,hq,hp0,hInd⟩ := zorn_plane_has_independent_vectors P hP
  have hq0 : q ≠ 0 := by simpa using hInd 0
  have hGeom := zorn_null_pencil_geometry hp0 hInd (hPN p hp) (hPN q hq)
    (zorn_plane_members_polar_zero hPN hp hq)
  have hUW (u : Vec 8 F) (hu : u ∈ U) (w : Vec 8 F) (hw : w ∈ W) (x : Vec 8 F) :
      zornPolar (zorn x u) w = 0 := by
    have huK : u ∈ zornCommonRightKernel p q := ⟨hPB p hp hp0 u hu,hPB q hq hq0 u hu⟩
    have hImage : zorn x u ∈ zornPencilImage p q := by
      rw [← hGeom.2.2]
      exact Submodule.subset_span ⟨x,u,huK,rfl⟩
    have hPair : zornPencilImage p q ≤ (zornPolarForm w).ker := by
      apply sup_le
      · rintro _ ⟨v,rfl⟩
        change zornPolar w (zorn p v) = 0
        rw [zornPolar_symm]
        exact hPC p hp hp0 w hw v
      · rintro _ ⟨v,rfl⟩
        change zornPolar w (zorn q v) = 0
        rw [zornPolar_symm]
        exact hPC q hq hq0 w hw v
    have h : zornPolar w (zorn x u) = 0 := hPair hImage
    rwa [zornPolar_symm] at h
  have hWN : TotallySingular W := by
    intro w hw
    have hK : w ∈ (zornLeft (zornConjugate p)).ker := by
      change zorn (zornConjugate p) w = 0
      apply zornPolarForm_nondegenerate.2
      intro v
      change zornPolar v (zorn (zornConjugate p) w) = 0
      rw [← zorn_polar_adjoint]
      exact hPC p hp hp0 w hw v
    rw [zornLeft_ker_eq_range_conjugate (zornConjugate_ne_zero hp0)
      ((zornNorm_conjugate p).trans (hPN p hp)),zornConjugate_involutive] at hK
    exact zorn_range_image_totally_singular_of_null_left p (hPN p hp) w hK
  have hYW (y : Vec 8 F) (hy : y ∈ Y) (w : Vec 8 F) (hw : w ∈ W) (x : Vec 8 F) :
      zornPolar (zorn x y) w = 0 := by
    by_cases hy0 : y = 0
    · simp [hy0,zornPolar]
    have hNull : TotallySingular (zornRight y).range := by
      rintro _ ⟨t,rfl⟩
      change zornNorm (zorn t y) = 0
      rw [zornNorm_mul,hYN y hy,mul_zero]
    exact zorn_polar_complement_annihilates_full_null_image (zornRight y)
      (zornRight_four_at_null hy0 (hYN y hy)) hNull A C hA hC
      (fun a ha c hc => hAYC a ha y hy c hc) w hw x
  obtain ⟨s,hs,t,ht,hs0,hst⟩ := zorn_plane_has_independent_vectors W hW
  let e := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  let K := zornCommonRightKernel s t
  have hK : finrank F K = 2 := (zorn_null_pencil_geometry hs0 hst (hWN s hs)
    (hWN t ht) (zorn_plane_members_polar_zero hWN hs ht)).1
  have hMap (M : Submodule F (Vec 8 F)) (hM : finrank F M = 2)
      (h : ∀ v ∈ M, ∀ w ∈ W, ∀ x, zornPolar (zorn x v) w = 0) :
      M.map e.toLinearMap = K := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,hv,rfl⟩
      constructor
      · change zorn s (zornConjugate v) = 0
        apply zornPolarForm_nondegenerate.2
        intro x
        change zornPolar x (zorn s (zornConjugate v)) = 0
        rw [← zorn_polar_right_adjoint]
        exact h v hv s hs x
      · change zorn t (zornConjugate v) = 0
        apply zornPolarForm_nondegenerate.2
        intro x
        change zornPolar x (zorn t (zornConjugate v)) = 0
        rw [← zorn_polar_right_adjoint]
        exact h v hv t ht x
    · rw [e.finrank_map_eq,hM,hK]
  have hYU : Y = U := Submodule.map_injective_of_injective e.injective
    ((hMap Y hY hYW).trans (hMap U hU hUW).symm)
  intro x y hy z hz
  by_cases hz0 : z = 0
  · simp [hz0,zornPolar]
  let L := (zornRight z).comp (zornConjugateLinear (F := F))
  have hRange : L.range = (zornRight z).range := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨zornConjugate v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨zornConjugate v,?_⟩
      change zorn (zornConjugate (zornConjugate v)) z = zorn v z
      rw [zornConjugate_involutive]
  have hRank : finrank F L.range = 4 := by rw [hRange,zornRight_four_at_null hz0 (hZN z hz)]
  have hNull : TotallySingular L.range := by
    rintro _ ⟨v,rfl⟩
    change zornNorm (zorn (zornConjugate v) z) = 0
    rw [zornNorm_mul,hZN z hz,mul_zero]
  have h := zorn_polar_complement_annihilates_full_null_image L hRank hNull A B hA hB (fun a ha b hb => by
    change zornPolar (zorn (zornConjugate a) z) b = 0
    rw [zornPolar_symm,← zorn_polar_adjoint]
    exact hABZ a ha b hb z hz)
  rw [hYU] at hy
  rw [zorn_polar_adjoint,zornPolar_symm]
  exact h y hy x

end OctonionRank
