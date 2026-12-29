import StripCutVariation
import StripCutInserts
/-! A uniform error bound for the original normalized complex insertion, including negative integer level. No absolute-value replacement is made in the expectation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

def expected (β : ℝ) (k : ℤ) (U : Mask (Field N)) :=
  (∫ z, U.f z • density β k z ∂prior N) / Torus.Z N β k

def exactPair (β : ℝ) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :=
  expected β k (sliced u m n)

lemma compare_laws (β : ℝ) (k : ℤ) (U : Mask (Field N)) (j : ℕ) :
    ‖measuredCharge β j k.natAbs U / (Bridge.Chart.signedSum β k.natAbs j N : ℂ) -
      (∫ z, U.f z • fullLaw β k z ∂prior N)‖ ≤ variation β k N j := by
  have g : measuredCharge β j k.natAbs U / (Bridge.Chart.signedSum β k.natAbs j N : ℂ) =
      ∫ z, U.f z • polyLaw β k j z ∂prior N := by
    rw [measuredCharge,← integral_div]
    exact integral_congr_ae (.of_forall fun z => by simp [polyLaw,Complex.real_smul,mul_div_assoc])
  rw [g,← integral_sub (U.int (poly_cont _ _ _)) (U.int (full_cont _ _))]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono ((U.int (poly_cont β k j)).sub (U.int (full_cont β k))).norm
    (((poly_cont β k j).sub (full_cont β k)).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro z
  simp only [← smul_sub,norm_smul,Real.norm_of_nonneg (U.pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (U.hi _)

lemma expected_sign (p : 0 ≤ β) (k : ℤ) (U : Mask (Field N)) :
    let y := ∫ z, U.f z • fullLaw β k z ∂prior N
    expected β k U = if k < 0 then conj y else y := by
  have v : (∫ z, U.f z • fullLaw β k z ∂prior N) =
      (∫ z, U.f z • density β (k.natAbs : ℤ) z ∂prior N) / ((Torus.Z N β k).re : ℂ) := by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun z => by simp [fullLaw,Complex.real_smul,mul_div_assoc])
  dsimp only
  rw [v,expected,(strict_trace N p k).1,Complex.ofReal_re]
  by_cases e : k < 0
  · rw [if_pos e,map_div₀,Complex.conj_ofReal,← integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [density,determinant,if_pos e,if_neg (not_lt.mpr (Int.natCast_nonneg k.natAbs)),
      Int.natAbs_natCast,Complex.real_smul,map_mul,map_pow,Complex.conj_ofReal]
    rfl
  rw [if_neg e,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt e)]

lemma finite_real (e : Inserts H β k A B j) (u : SliceTest A B) (m n : ℕ) :
    measuredCharge β j k.natAbs (sliced u m n) / (Bridge.Chart.signedSum β k.natAbs j
      (dim (height2 (m+1) (n+1)) A B) : ℂ) = (finiteValue β k j u m n : ℂ) := by
  obtain ⟨P,_,_,r⟩ := e u
  rw [finiteValue,← r,expand_trace,Complex.ofReal_re,Complex.ofReal_div]

theorem compare_pair (p : 0 ≤ β) (e : Inserts H β k A B j) (u : SliceTest A B) (m n : ℕ) :
    dist (exactPair β k u m n) (finiteValue β k j u m n : ℂ) ≤
      variation β k (dim (height2 (m+1) (n+1)) A B) j := by
  have b := compare_laws β k (sliced u m n) j
  rw [finite_real e] at b
  rw [dist_comm,dist_eq_norm,exactPair,expected_sign p]
  split
  · simpa only [map_sub,Complex.conj_ofReal,RCLike.norm_conj] using
      (show ‖conj ((finiteValue β k j u m n : ℂ) -
        (∫ z, (sliced u m n).f z • fullLaw β k z ∂prior _))‖ ≤ _ from
        (Complex.norm_conj _).trans_le b)
  exact b

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
