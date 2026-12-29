import StripCutWordBandEventL2WilsonDispBank
/-! The mean trace differs from the shifted unit mask by a fixed affine change. The upper bound is valid pointwise at each field configuration. -/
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
open Rectangle
variable {x : Plane.Base N} {e : Plane.Edge N}

def Usable (x : Plane.Base N) (m n : ℕ) (E : Finset (Plane.Edge N)) :=
  ∀ e ∈ E, Once (fun X => loop X x m n) e

lemma shift_mean [Nonempty J] (f : J → ℝ) :
    2 * mean (fun j => (1 + f j)/2) - 1 = mean f := by
  have z : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  simp only [mean,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  field_simp
  ring

lemma weight_eq (x : Plane.Base N) (m n r : ℕ) (X : Links N) :
    2 * (Rectangle.spread x m n r).f X - 1 =
      weight (fun U => loop U x m n) (bank r X) :=
  shift_mean (fun s : Choices N r => halfTrace (loop (Rectangle.modify s X) x m n))

theorem exact_product {E : Finset (Plane.Edge N)} (u : Usable x m n E)
    (r : ℕ) (X : Links N) :
    (2 * (Rectangle.spread x m n r).f X - 1)^2 ≤ ∏ e ∈ E, (1 - cost r e X) := by
  rw [weight_eq]
  exact product _ E u (bank r X)

theorem attenuate {E : Finset (Plane.Edge N)} (u : Usable x m n E)
    (r : ℕ) (X : Links N) :
    (2 * (Rectangle.spread x m n r).f X - 1)^2 ≤ exp (-total r E X) := by
  rw [weight_eq]
  exact exponential_bound _ E u (bank r X)

lemma total_nn (r : ℕ) (E : Finset (Plane.Edge N)) (X : Links N) : 0 ≤ total r E X :=
  sum_nonneg fun _ _ => loss_nonneg _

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
