import OctonionRank.LowerBound.SpinFrame

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def spinXi (D : (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F)) : Vec 4 F →ₗ[F] Vec 4 F :=
  (LinearMap.fst F _ _).comp (D.comp (LinearMap.inr F _ _)) +
    (LinearMap.snd F _ _).comp (D.comp (LinearMap.inl F _ _))

def spinDyad (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F) :
    (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F) :=
  b.smulRight c

theorem spin_dyad_xi_apply (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F) (v : Vec 4 F) :
    spinXi (spinDyad b c) v = b (0,v) • c.1 + b (v,0) • c.2 := rfl

theorem spin_dyad_xi_rank_le_two (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F) :
    finrank F (spinXi (spinDyad b c)).range ≤ 2 := by
  let W := Submodule.span F ({c.1,c.2} : Set (Vec 4 F))
  have hsub : (spinXi (spinDyad b c)).range ≤ W := by
    rintro _ ⟨v,rfl⟩
    rw [spin_dyad_xi_apply]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  apply (Submodule.finrank_mono hsub).trans
  let u : Fin 2 → Vec 4 F := ![c.1,c.2]
  have hSet : Set.range u = ({c.1,c.2} : Set (Vec 4 F)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [u]
    · intro h
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact ⟨0,rfl⟩
      · rw [Set.mem_singleton_iff.mp h]
        exact ⟨1,rfl⟩
  change finrank F (Submodule.span F ({c.1,c.2} : Set (Vec 4 F))) ≤ 2
  rw [← hSet]
  exact (finrank_range_le_card u).trans_eq (Fintype.card_fin 2)

theorem complementary_kernels_of_two_shift_ranks
    (X : Vec 4 F →ₗ[F] Vec 4 F) (s t : F) (hst : s ≠ t)
    (hs : finrank F (X + s • LinearMap.id).range ≤ 2)
    (ht : finrank F (X + t • LinearMap.id).range ≤ 2) :
    let U : Submodule F (Vec 4 F) := (X + s • LinearMap.id).ker
    let V : Submodule F (Vec 4 F) := (X + t • LinearMap.id).ker
    IsCompl U V ∧ finrank F U = 2 ∧ finrank F V = 2 ∧
      (X + s • LinearMap.id).range = V ∧ (X + t • LinearMap.id).range = U := by
  let U := (X + s • LinearMap.id).ker
  let V := (X + t • LinearMap.id).ker
  have h4 : finrank F (Vec 4 F) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hu2 := (X + s • LinearMap.id).finrank_range_add_finrank_ker
  have hv2 := (X + t • LinearMap.id).finrank_range_add_finrank_ker
  change _ + finrank F U = _ at hu2
  change _ + finrank F V = _ at hv2
  have hD : Disjoint U V := by
    refine disjoint_iff.mpr ?_
    ext w
    constructor
    · rintro ⟨hwU,hwV⟩
      change X w + s • w = 0 at hwU
      change X w + t • w = 0 at hwV
      have he : s • w = t • w := add_left_cancel (hwU.trans hwV.symm)
      have hz : (s-t) • w = 0 := by rw [sub_smul,he,sub_self]
      exact (Submodule.mem_bot F).mpr ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hst))
    · intro h
      rw [(Submodule.mem_bot F).mp h]
      exact ⟨U.zero_mem,V.zero_mem⟩
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hD.eq_bot,finrank_bot,add_zero] at hDim
  have hLe := Submodule.finrank_le (U ⊔ V)
  have hU : finrank F U = 2 := by omega
  have hV : finrank F V = 2 := by omega
  have hSup : U ⊔ V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hcompl : IsCompl U V := ⟨hD,codisjoint_iff.mpr hSup⟩
  have hImage (s t : F) (hst : s ≠ t) :
      (X + t • LinearMap.id).ker ≤ (X + s • LinearMap.id).range := by
    intro y hy
    change X y + t • y = 0 at hy
    have hy' : X y = -(t • y) := eq_neg_of_add_eq_zero_left hy
    refine ⟨(s-t)⁻¹ • y, ?_⟩
    change X ((s-t)⁻¹ • y) + s • ((s-t)⁻¹ • y) = y
    rw [map_smul,smul_comm s (s-t)⁻¹,← smul_add,hy',add_comm,← sub_eq_add_neg,← sub_smul,
      smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hst),one_smul]
  refine ⟨hcompl,hU,hV,?_,?_⟩
  · exact (Submodule.eq_of_le_of_finrank_le (hImage s t hst) (by omega : _ ≤ finrank F V)).symm
  · exact (Submodule.eq_of_le_of_finrank_le (hImage t s hst.symm) (by omega : _ ≤ finrank F U)).symm

theorem spin_dyad_xi_rank_two_supports
    (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F)
    (h : finrank F (spinXi (spinDyad b c)).range = 2) :
    let X := spinXi (spinDyad b c)
    c.1 ∈ X.range ∧ c.2 ∈ X.range ∧ ∀ u ∈ X.ker, b (u,0) = 0 ∧ b (0,u) = 0 := by
  let X := spinXi (spinDyad b c)
  let C : (F × F) →ₗ[F] Vec 4 F :=
    (LinearMap.fst F F F).smulRight c.1 + (LinearMap.snd F F F).smulRight c.2
  have hC (s t : F) : C (s,t) = s • c.1 + t • c.2 := rfl
  have hSub : X.range ≤ C.range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨(b (0,v),b (v,0)),rfl⟩
  have hDim : finrank F C.range ≤ 2 := by
    have hCdim := C.finrank_range_add_finrank_ker
    rw [Module.finrank_prod,Module.finrank_self] at hCdim
    omega
  have hr : X.range = C.range := Submodule.eq_of_le_of_finrank_le hSub (h ▸ hDim)
  have hDim' : finrank F C.ker = 0 := by
    have hd := C.finrank_range_add_finrank_ker
    rw [Module.finrank_prod,Module.finrank_self,← hr] at hd
    change finrank F X.range = 2 at h
    omega
  have hInj : Function.Injective C := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hDim')
  change c.1 ∈ X.range ∧ c.2 ∈ X.range ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hr]
    exact ⟨(1,0),by rw [hC,one_smul,zero_smul,add_zero]⟩
  · rw [hr]
    exact ⟨(0,1),by rw [hC,one_smul,zero_smul,zero_add]⟩
  · intro u hu
    have hc : C (b (0,u),b (u,0)) = 0 := hu
    have he := hInj (hc.trans (map_zero C).symm)
    exact ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩

theorem low_rank_shift_matches_one_of_two
    (X : Vec 4 F →ₗ[F] Vec 4 F) (s t r : F) (hst : s ≠ t)
    (hs : finrank F (X + s • LinearMap.id).range ≤ 2)
    (ht : finrank F (X + t • LinearMap.id).range ≤ 2)
    (hr : finrank F (X + r • LinearMap.id).range ≤ 2) :
    r = s ∨ r = t := by
  by_contra! hn
  let U : Submodule F (Vec 4 F) := (X + s • LinearMap.id).ker
  let V : Submodule F (Vec 4 F) := (X + t • LinearMap.id).ker
  obtain ⟨hCompl,_,_,_,_⟩ := complementary_kernels_of_two_shift_ranks X s t hst hs ht
  have hKer : (X + r • LinearMap.id).ker = ⊥ := by
    ext w
    rw [Submodule.mem_bot]
    constructor
    · intro hw
      have hTop : U ⊔ V = ⊤ := hCompl.sup_eq_top
      have h : w ∈ U ⊔ V := hTop ▸ Submodule.mem_top
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
      have hU : X u + s • u = 0 := hu
      have hV : X v + t • v = 0 := hv
      have hC : X (u+v) + r • (u+v) = 0 := hw
      rw [map_add,smul_add,add_add_add_comm,eq_neg_of_add_eq_zero_left hU,
        eq_neg_of_add_eq_zero_left hV,add_comm (-(s • u)),add_comm (-(t • v)),
        ← sub_eq_add_neg,← sub_eq_add_neg,← sub_smul,← sub_smul] at hC
      have he : (r-s) • u = -((r-t) • v) := eq_neg_of_add_eq_zero_left hC
      have huV : (r-s) • u ∈ V := he.symm ▸ V.neg_mem (V.smul_mem _ hv)
      have huU : (r-s) • u ∈ U := U.smul_mem _ hu
      have hz : (r-s) • u ∈ U ⊓ V := ⟨huU,huV⟩
      rw [hCompl.disjoint.eq_bot,Submodule.mem_bot] at hz
      have hu0 : u = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn.1)
      rw [hz,zero_add] at hC
      have hv0 : v = 0 := (smul_eq_zero.mp hC).resolve_left (sub_ne_zero.mpr hn.2)
      rw [hu0,hv0,zero_add]
    · intro h
      rw [h]
      exact (X + r • LinearMap.id).ker.zero_mem
  have hRank := (X + r • LinearMap.id).finrank_range_add_finrank_ker
  rw [hKer,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hRank
  omega

end OctonionRank
