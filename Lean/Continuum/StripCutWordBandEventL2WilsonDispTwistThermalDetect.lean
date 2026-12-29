import StripCutWordBandEventL2WilsonDispTwistThermalReplace
/-! Pointwise positivity follows from the mask inequalities by full support of product Haar. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}


variable {A B l : ℕ}

def negative (x : ℝ) := min 1 (max 0 (-x))

lemma detects {x : ℝ} (h : x < 0) : 0 < negative x :=
  lt_min one_pos (lt_max_of_lt_right (neg_pos.mpr h))

lemma negative_sign (x : ℝ) : 0 ≤ -(negative x*x) := by
  by_cases h : x < 0
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (detects h).le h.le)
  simp [negative,max_eq_left (neg_nonpos.mpr (le_of_not_gt h))]

theorem detect {G : SliceSpace A B → ℝ} (m l : ℕ) (c : Continuous G)
    (e : ∀ f : SliceTest A B, 0 ≤ ∫ U, f.f (atSlice A B m l U) * G (atSlice A B m l U)
      ∂prior (Conditional.box A B m l)) (X : SliceSpace A B) : 0 ≤ G X := by
  by_contra! h
  letI := Laws.prior_open (Conditional.box A B m l)
  have r : Continuous (negative ∘ G) := continuous_const.min (continuous_const.max c.neg)
  let f : SliceTest A B := ⟨_,r.measurable,fun _ => le_min zero_le_one (le_max_left _ _),
    fun _ => min_le_left _ _⟩
  let F := fun U => -(f.f (atSlice A B m l U) * G (atSlice A B m l U))
  have b : Continuous F :=
    ((r.comp (slice_cont _ _ _ _)).mul (c.comp (slice_cont _ _ _ _))).neg
  have t : F (replace m l X 1) ≠ 0 := by
    unfold F
    rw [replace_read]
    exact neg_ne_zero.mpr (mul_ne_zero (detects h).ne' h.ne)
  have z : 0 < ∫ U, F U ∂prior (Conditional.box A B m l) :=
    integral_pos_of_integrable_nonneg_nonzero b
      (b.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => negative_sign _) t
  unfold F at z
  rw [integral_neg] at z
  exact (not_lt_of_ge (neg_nonpos.mpr (e f))) z

end Thermal

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
