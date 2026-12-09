import OctonionRank.BorderRank.Basic
import Mathlib.RingTheory.LaurentSeries

/-! The four-bit convolution degeneration of split Zorn multiplication.
Each bit contributes a regular polynomial with a two-term decomposition
away from zero. Taking their product gives sixteen terms over the prime field. -/

namespace OctonionRank
namespace BorderDegeneration

private def leftMask : Fin 8 → ℕ := ![0, 14, 13, 11, 1, 2, 4, 15]
private def rightMask : Fin 8 → ℕ := ![0, 9, 10, 12, 14, 13, 11, 7]
private def outMask : Fin 8 → ℕ := ![0, 9, 10, 12, 1, 2, 4, 8]
private def bit (m : ℕ) (q : Fin 4) := m.testBit q

private def bitMatches (a b c : Bool) : Bool := (xor a b) == c

private theorem support_binary : ∀ i j k : Fin 8,
    (zornTensor : Tensor 8 8 8 (ZMod 2)) i j k =
      if ∀ q, bitMatches (bit (leftMask i) q) (bit (rightMask j) q) (bit (outMask k) q)
      then 1 else 0 := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 4000000 in decide

private def localArc {R : Type*} [CommRing R] (t : R) (a b c : Bool) : R :=
  (if bitMatches a b c then 1 else 0) + (if a && b then t else 0)

private def input {R : Type*} [CommRing R] (t : R) (s a : Bool) : R :=
  if s && a then 1 + t else 1

private def output {L : Type*} [Field L] (t : L) (s c : Bool) : L :=
  (if !s && !c then 1 + t else 1) / t

private theorem local_terms {L : Type*} [Field L] [CharP L 2]
    (t : L) (ht : t ≠ 0) (a b c : Bool) :
    localArc t a b c = ∑ s : Bool, input t s a * input t s b * output t s c := by
  cases a <;> cases b <;> cases c <;>
    simp [localArc, bitMatches, input, output] <;>
    field_simp <;> ring_nf <;> simp [show (3 : L) = 1 by rw [show (3 : L) = 2 + 1 by ring, CharTwo.two_eq_zero, zero_add], CharTwo.two_eq_zero]

def arc {R : Type*} [CommRing R] (t : R) : Tensor 8 8 8 R :=
  fun i j k => ∏ q, localArc t (bit (leftMask i) q) (bit (rightMask j) q) (bit (outMask k) q)

private theorem map_arc {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : R) (i j k : Fin 8) :
    φ (arc t i j k) = arc (φ t) i j k := by
  simp [arc, localArc, apply_ite φ]

theorem arc_zero {F : Type*} [Field F] [CharP F 2] : arc (0 : F) = zornTensor := by
  funext i j k
  rw [← map_zornTensor (ZMod.castHom (dvd_refl 2) F) i j k, support_binary]
  simp only [arc, localArc, ite_self, add_zero, apply_ite, map_one, map_zero]
  split_ifs with h
  · simp [h]
  · obtain ⟨q, hq⟩ := Classical.not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

private noncomputable def labels : (Fin 4 → Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by simp)

/-- The generic fiber in the four-bit construction has a decomposition of length sixteen. -/
noncomputable def decomposition {L : Type*} [Field L] [CharP L 2] (t : L) (ht : t ≠ 0) :
    Decomposition (arc t) 16 where
  a s i := ∏ q, input t (labels.symm s q) (bit (leftMask i) q)
  b s j := ∏ q, input t (labels.symm s q) (bit (rightMask j) q)
  c s k := ∏ q, output t (labels.symm s q) (bit (outMask k) q)
  coefficients i j k := by
    rw [← Equiv.sum_comp labels]
    simp only [Equiv.symm_apply_apply, ← Finset.prod_mul_distrib,
      arc, local_terms t ht, Fintype.prod_sum]

end BorderDegeneration

/-- A length-`r` family over the ground field. The pure summands may have
poles, while their sum has power-series coefficients and constant term `T`. -/
def HasLaurentDegeneration {F : Type*} [Field F] {m n p : ℕ} (T : Tensor m n p F) (r : ℕ) : Prop :=
  ∃ Q : Tensor m n p (PowerSeries F),
    (∀ i j k, PowerSeries.constantCoeff (Q i j k) = T i j k) ∧
    Nonempty (Decomposition (fun i j k => HahnSeries.ofPowerSeries ℤ F (Q i j k)) r)

theorem HasLaurentDegeneration.borderRankLE {F : Type*} [Field F] {m n p r : ℕ}
    {T : Tensor m n p F} (h : HasLaurentDegeneration T r) : BorderRankLE T r := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  have he : (fun i j k => PowerSeries.constantCoeff (Q i j k)) = T :=
    funext fun i => funext fun j => funext (hQ i j)
  rw [← he]
  apply borderRankLE_of_specialization (F := F) (R := PowerSeries F) (L := LaurentSeries F)
    PowerSeries.C PowerSeries.constantCoeff _ (HahnSeries.ofPowerSeries ℤ F)
    HahnSeries.ofPowerSeries_injective Q d
  exact RingHom.ext fun x => PowerSeries.constantCoeff_C x

theorem zorn_laurentDegeneration_sixteen {F : Type*} [Field F] [CharP F 2] :
    HasLaurentDegeneration (zornTensor : Tensor 8 8 8 F) 16 := by
  let φ := HahnSeries.ofPowerSeries ℤ F
  let : CharP (LaurentSeries F) 2 :=
    charP_of_injective_ringHom (φ.comp (PowerSeries.C (R := F))).injective 2
  have ht : φ PowerSeries.X ≠ 0 := fun he =>
    PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective (he.trans (map_zero φ).symm))
  refine ⟨BorderDegeneration.arc PowerSeries.X, fun i j k => ?_, ?_⟩
  · rw [BorderDegeneration.map_arc, PowerSeries.constantCoeff_X, BorderDegeneration.arc_zero]
  · have he : (fun i j k => φ (BorderDegeneration.arc PowerSeries.X i j k)) =
        BorderDegeneration.arc (φ PowerSeries.X) :=
      funext fun i => funext fun j => funext fun k => BorderDegeneration.map_arc _ _ i j k
    rw [show HahnSeries.ofPowerSeries ℤ F = φ from rfl, he]
    exact ⟨BorderDegeneration.decomposition _ ht⟩

/-- Split octonion multiplication has geometric border rank at most sixteen
over every field of characteristic two. -/
theorem borderRank_le_16_characteristicTwo {F : Type*} [Field F] [CharP F 2] :
    BorderRankLE (zornTensor : Tensor 8 8 8 F) 16 := by
  let R := Polynomial F
  let L := FractionRing R
  let φ := algebraMap R L
  have hinj : Function.Injective φ := IsFractionRing.injective R L
  have ht : φ Polynomial.X ≠ 0 := fun h =>
    Polynomial.X_ne_zero (hinj (h.trans (map_zero φ).symm))
  let Q := BorderDegeneration.arc (Polynomial.X : R)
  have hg : (fun i j k => φ (Q i j k)) = BorderDegeneration.arc (φ Polynomial.X) := by
    funext i j k
    exact BorderDegeneration.map_arc _ _ i j k
  have hs : (fun i j k => Polynomial.evalRingHom (0 : F) (Q i j k)) = zornTensor := by
    funext i j k
    rw [BorderDegeneration.map_arc, show Polynomial.evalRingHom (0 : F) Polynomial.X = 0 from Polynomial.eval_X,
      BorderDegeneration.arc_zero]
  rw [← hs]
  apply borderRankLE_of_specialization Polynomial.C _ (by ext x; simp) φ hinj Q
  rw [hg]
  exact BorderDegeneration.decomposition _ ht

end OctonionRank
