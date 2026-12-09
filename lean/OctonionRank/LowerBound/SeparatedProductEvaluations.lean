import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.EquivFin

namespace OctonionRank

open Module
open scoped BigOperators

variable {F I K : Type*} [Field F] [DecidableEq I] [Fintype K]

theorem nonzero_linear_form_has_nonzero_evaluation {V : Type*} [AddCommGroup V] [Module F V]
    (a : V →ₗ[F] F) (ha : a ≠ 0) : ∃ v, a v ≠ 0 := by
  classical
  by_contra! h
  exact ha (LinearMap.ext h)

theorem nonproportional_linear_forms_have_separating_evaluation {V : Type*} [AddCommGroup V] [Module F V]
    (a b : V →ₗ[F] F) (hb : b ≠ 0) (h : ∀ s : F, a ≠ s • b) :
    ∃ v, a v ≠ 0 ∧ b v = 0 := by
  classical
  by_contra! hn
  obtain ⟨w,hw⟩ := nonzero_linear_form_has_nonzero_evaluation b hb
  let u := (b w)⁻¹ • w
  have hu : b u = 1 := by
    change b ((b w)⁻¹ • w) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  apply h (a u)
  apply LinearMap.ext
  intro v
  let z := v - b v • u
  have hz : b z = 0 := by
    change b (v - b v • u) = 0
    rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self]
  have ha : a z = 0 := Classical.not_not.mp (fun h => hn z h hz)
  change a (v - b v • u) = 0 at ha
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at ha
  change a v = a u * b v
  rw [ha,mul_comm]

theorem linear_forms_proportional_of_common_nonzero_root {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (hV : Module.finrank F V = 2)
    (a b : V →ₗ[F] F) (ha : a ≠ 0) (hb : b ≠ 0) (w : V) (hw : w ≠ 0) (ha0 : a w = 0) (hb0 : b w = 0) :
    ∃ s : F, s ≠ 0 ∧ a = s • b := by
  classical
  obtain ⟨v,hv⟩ := nonzero_linear_form_has_nonzero_evaluation b hb
  have hSurj : Function.Surjective b := by
    intro t
    refine ⟨(t*(b v)⁻¹) • v,?_⟩
    rw [map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hv,mul_one]
  have hDim := b.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_self,hV] at hDim
  have hSpan : Submodule.span F {w} = b.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hb0))
    · rw [finrank_span_singleton hw]
      omega
  have he : ∃ s : F, a = s • b := by
    by_contra! h
    obtain ⟨u,hu,hbU⟩ := nonproportional_linear_forms_have_separating_evaluation a b hb h
    have hKer : b.ker ≤ a.ker := by
      rw [← hSpan]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr ha0))
    exact hu (LinearMap.mem_ker.mp (hKer (LinearMap.mem_ker.mpr hbU)))
  obtain ⟨s,hs⟩ := he
  exact ⟨s,fun h => ha (by rw [hs,h,zero_smul]),hs⟩

theorem product_evaluations_isolate_label {X : K → Type*}
    (a : I → ∀ k : K, X k → F) (S : Finset I) (i : I) (hi : i ∈ S)
    (hCard : S.card ≤ Fintype.card K + 1)
    (hNZ : ∀ k, ∃ x : X k, a i k x ≠ 0)
    (hSep : ∀ j ∈ S, j ≠ i → ∀ k, ∃ x : X k, a i k x ≠ 0 ∧ a j k x = 0) :
    ∃ x : ∀ k, X k, (∏ k, a i k (x k)) ≠ 0 ∧
      ∀ j ∈ S, j ≠ i → (∏ k, a j k (x k)) = 0 := by
  classical
  let T := S.erase i
  have hT : Fintype.card T ≤ Fintype.card K := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem hi]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hT
  have hChoice (k : K) : ∃ x : X k, a i k x ≠ 0 ∧ ∀ j : T, e j = k → a j.1 k x = 0 := by
    by_cases hk : ∃ j : T, e j = k
    · obtain ⟨j,hj⟩ := hk
      obtain ⟨x,hx,hj0⟩ := hSep j.1 (Finset.mem_erase.mp j.2).2 (Finset.mem_erase.mp j.2).1 k
      exact ⟨x,hx,fun j' h' => (e.injective (hj.symm ▸ h')).symm ▸ hj0⟩
    · obtain ⟨x,hx⟩ := hNZ k
      exact ⟨x,hx,fun j he => (hk ⟨j,he⟩).elim⟩
  choose x hx hZero using hChoice
  refine ⟨x,Finset.prod_ne_zero_iff.mpr (fun k _ => hx k),?_⟩
  intro j hj hji
  let j' : T := ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩⟩
  exact Finset.prod_eq_zero (Finset.mem_univ (e j')) (hZero (e j') j' rfl)

theorem independent_product_evaluations {X : K → Type*}
    (a : I → ∀ k : K, X k → F) (S : Finset I) (hCard : S.card ≤ Fintype.card K + 1)
    (hNZ : ∀ i ∈ S, ∀ k, ∃ x : X k, a i k x ≠ 0)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ k, ∃ x : X k, a i k x ≠ 0 ∧ a j k x = 0) :
    LinearIndependent F (fun i : S => fun x : ∀ k, X k => ∏ k, a i.1 k (x k)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨x,hi,hx⟩ := product_evaluations_isolate_label a S i.1 i.2 hCard (hNZ i.1 i.2) (hSep i.1 i.2)
  have he := congrFun hc x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  rw [Finset.sum_eq_single i (fun j _ hj => by
    have hj' : j.1 ≠ i.1 := fun h => hj (Subtype.ext h)
    rw [hx j.1 j.2 hj',mul_zero]) (by simp)] at he
  exact (mul_eq_zero.mp he).resolve_right hi

theorem coefficients_of_product_relation_all_zero_or_all_nonzero {X : K → Type*} [Fintype I]
    (a : I → ∀ k : K, X k → F) (c : I → F) (hCard : Fintype.card I = Fintype.card K + 2)
    (hNZ : ∀ i k, ∃ x : X k, a i k x ≠ 0)
    (hSep : ∀ i j, j ≠ i → ∀ k, ∃ x : X k, a i k x ≠ 0 ∧ a j k x = 0)
    (hRelation : ∀ x : ∀ k, X k, (∑ i, c i * ∏ k, a i k (x k)) = 0) :
    (∀ i, c i = 0) ∨ (∀ i, c i ≠ 0) := by
  classical
  by_cases h : ∀ i, c i ≠ 0
  · exact Or.inr h
  left
  push Not at h
  obtain ⟨j,hj⟩ := h
  let S : Finset I := Finset.univ.filter fun i => c i ≠ 0
  have hjS : j ∉ S := by simp [S,hj]
  have hProper : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S,fun h =>
    hjS (h.symm ▸ Finset.mem_univ j)⟩
  have hCount := Finset.card_lt_card hProper
  rw [Finset.card_univ,hCard] at hCount
  have hLI := independent_product_evaluations a S (by omega)
    (fun i _ k => hNZ i k) (fun i _ j _ he k => hSep i j he k)
  have hZero : (∑ i : S, c i.1 • (fun x : ∀ k, X k => ∏ k, a i.1 k (x k))) = 0 := by
    funext x
    rw [Finset.sum_apply]
    change (∑ i : S, c i.1 * ∏ k, a i.1 k (x k)) = 0
    rw [Finset.sum_coe_sort S (fun i => c i * ∏ k, a i k (x k))]
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have he : c i = 0 := by simpa [S] using hi
      rw [he,zero_mul])]
    exact hRelation x
  intro i
  by_cases hi : i ∈ S
  · exact Fintype.linearIndependent_iff.mp hLI _ hZero ⟨i,hi⟩
  · simpa [S] using hi

end OctonionRank
