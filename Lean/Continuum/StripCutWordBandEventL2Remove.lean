import StripCutWordBandEventL2Factor
import StripCutWordBandEventL2Forest
/-! After a continuous gauge choice erases a forest, retaining the other rotated links preserves all information. Raw deletion without rotation is a different operation. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

variable {E : Finset (Plane.Edge N)}

abbrev Remaining (N : Shape) (E : Finset (Plane.Edge N)) :=
  {j : Plane.Edge N // j ∉ E} → SU

def reduce (d : SectionAt N E) (x : Links N) : Remaining N E :=
  fun j => spin N (d.frame x) x j.val

def restore (N : Shape) (E : Finset (Plane.Edge N)) (q : Remaining N E) : Links N :=
  fun j => if h : j ∈ E then 1 else q ⟨j,h⟩

lemma restore_meas (N : Shape) (E : Finset (Plane.Edge N)) :
    Measurable (restore N E) := by
  apply measurable_pi_lambda
  intro j
  by_cases e : j ∈ E
  · simp only [restore,dif_pos e]
    exact measurable_const
  simp only [restore,dif_neg e]
  exact measurable_pi_apply _

lemma reduce_meas (d : SectionAt N E) : Measurable (reduce d) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply j.val).comp
    ((spin_cont N).comp (d.cont.prodMk continuous_id)).measurable

lemma restore_reduce (d : SectionAt N E) (x : Links N) :
    restore N E (reduce d x) = spin N (d.frame x) x := by
  funext j
  by_cases h : j ∈ E
  · rw [restore,dif_pos h,d.fixed x j h]
  rw [restore,dif_neg h]
  rfl

theorem sufficient (d : SectionAt N E) : Sufficient N (reduce d) := by
  intro n f a e
  refine ⟨f ∘ restore N E,a.comp (restore_meas N E),?_⟩
  funext x
  rw [Function.comp_apply,Function.comp_apply,restore_reduce,e]

theorem tree_reduction (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) {F : Finset (Plane.Edge (dim 1 A B))}
    (d : SectionAt (dim 1 A B) F) :
    let ρ := baseLaw β k A B m s r
    let ν := change β k u m s r
    seen ρ ν (reduce d) = value ρ ν :=
  lossless p k u m r z (reduce_meas d) (sufficient d)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
