import OctonionRank.LowerBound.GaleDimensions
import OctonionRank.LowerBound.SmoothConicGale

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

noncomputable def conicInputGaleRow
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (i : L) :
    Dual F ((conicTermInput d L).range.dualAnnihilator) := by
  classical
  exact (Module.Dual.eval F (L → F) (Pi.single i 1)).comp
    (conicTermInput d L).range.dualAnnihilator.subtype

noncomputable def conicOutputGaleRow
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (i : L) :
    Dual F (conicTermOutput d L).ker := galeEvaluation (conicTermOutput d L).ker i

theorem termEmbedding_single {ι : Type*} [DecidableEq ι] (A : Finset ι) (i : A) :
    termEmbedding (F := F) A (Pi.single i 1) = Pi.single i.1 1 := by
  classical
  funext j
  rw [termEmbedding_apply]
  by_cases hj : j = i.1
  · subst j
    rw [dite_eq_left i.2]
    simp
  · by_cases hm : j ∈ A
    · rw [dite_eq_left hm]
      have hh : (⟨j,hm⟩ : A) ≠ i := fun h => hj (congrArg Subtype.val h)
      simp [hh,hj]
    · rw [dite_eq_right hm]
      simp [hj]

theorem finrank_conic_output_gale_rows
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (A : Finset L) :
    finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) =
      finrank F ((conicTermOutput d L).ker.map (termProjection A)) := by
  classical
  let K := (conicTermOutput d L).ker
  let f := (termProjection (F := F) A).domRestrict K
  have hRange : f.range = K.map (termProjection (F := F) A) := by
    ext u
    exact ⟨fun ⟨x,hx⟩ => ⟨x.1,x.2,hx⟩, fun ⟨x,hx,hu⟩ => ⟨⟨x,hx⟩,hu⟩⟩
  have he (i : A) : (LinearMap.proj i).comp f = conicOutputGaleRow d L i.1 := by
    apply LinearMap.ext
    intro x
    rfl
  have hRows : Set.range (fun i : A => (LinearMap.proj i).comp f) =
      conicOutputGaleRow d L '' (A : Set L) := by
    ext u
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.1,i.2,(he i).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,he ⟨i,hi⟩⟩
  have h := finrank_pi_rows_eq_finrank_range f
  rw [hRows,hRange] at h
  exact h

theorem finrank_conic_input_gale_rows
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (A : Finset L) :
    finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) =
      finrank F ((conicTermInput d L).range.dualAnnihilator.map (termEmbedding A).dualMap) := by
  classical
  let K := (conicTermInput d L).range.dualAnnihilator
  let : AddCommGroup K := @Submodule.addCommGroup F (Dual F (L → F)) _ (inferInstance) _ K
  let J := termEmbedding (F := F) A
  let f := J.dualMap.domRestrict K
  let g : K →ₗ[F] (A → F) :=
    LinearMap.pi fun i => (Module.Dual.eval F (A → F) (Pi.single i 1)).comp f
  have hRange : f.range = K.map J.dualMap := by
    ext u
    exact ⟨fun ⟨x,hx⟩ => ⟨x.1,x.2,hx⟩, fun ⟨x,hx,hu⟩ => ⟨⟨x,hx⟩,hu⟩⟩
  have he (i : A) : (LinearMap.proj i).comp g = conicInputGaleRow d L i.1 := by
    apply LinearMap.ext
    intro φ
    change φ.1 (J (Pi.single i 1)) = φ.1 (Pi.single i.1 1)
    rw [termEmbedding_single]
  have hRows : Set.range (fun i : A => (LinearMap.proj i).comp g) =
      conicInputGaleRow d L '' (A : Set L) := by
    ext u
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.1,i.2,(he i).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,he ⟨i,hi⟩⟩
  have h := finrank_pi_rows_eq_finrank_range (F := F) (V := K) g
  rw [hRows] at h
  exact h.trans ((dual_evaluation_pi_same_rank f).trans (congrArg (fun W : Submodule F _ => finrank F W) hRange))

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_conic_gale_row_rank_sum
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) :
    let L := Finset.univ \ E
    let A := conicZeroLabels d E p q z t
    finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) +
      finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) = A.card := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let J := termEmbedding (F := F) A
  let P := termProjection (F := F) A
  let Δ := termDiagonalEquiv (fun i : A => dot (d.a i.1.1) z)
    (fun i => zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz
      hz E hE hEzero i.1.1 (Finset.mem_sdiff.mp i.1.2).2)
  have hEq : (B.range.comap J).map Δ.toLinearMap = C.ker.map P :=
    zorn_simple_conic_root_gale_image d p q z hp hq hpq hpz hqz hz E hE hEzero t
  have hDim := gale_restricted_annihilator_dimension B.range J
  have hIso := (Submodule.equivMapOfInjective Δ.toLinearMap Δ.injective (B.range.comap J)).finrank_eq
  change finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) +
    finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) = A.card
  rw [finrank_conic_input_gale_rows,finrank_conic_output_gale_rows]
  change finrank F (B.range.dualAnnihilator.map J.dualMap) + finrank F (C.ker.map P) = A.card
  rw [← hEq, ← hIso]
  simpa [Module.finrank_fintype_fun_eq_card] using hDim

end OctonionRank
