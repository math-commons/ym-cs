import StripCutWordBandEventL2Block
import StripCutWordBandEventL2Local
/-! Local tree erasure keeps exactly the response that was accessible through the observed links. The gauge depends only on the local input. -/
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
variable {N : Shape} {E F : Finset (Plane.Edge N)}

def erase (d : SectionAt N E) (F : Finset (Plane.Edge N)) (b : Block N (E ∪ F)) :
    Block N F :=
  let x := pad N (E ∪ F) b
  restrictTo N F (spin N (d.frame x) x)

lemma erase_cont (d : SectionAt N E) (F : Finset (Plane.Edge N)) :
    Continuous (erase d F) :=
  (restrict_cont N F).comp (((spin_cont N).comp
    (d.cont.prodMk continuous_id)).comp (pad_cont N (E ∪ F)))

lemma after_erase (d : SectionAt N E) (F : Finset (Plane.Edge N))
    {f : Mask (Links N)} (a : Uses N (E ∪ F) f) (h : FixedMask N f) (x : Links N) :
    f.f (pad N F (erase d F (restrictTo N (E ∪ F) x))) = f.f x := by
  let y := pad N (E ∪ F) (restrictTo N (E ∪ F) x)
  let w := spin N (d.frame y) y
  have q : f.f y = f.f x := a y x fun j l => padded _ l
  refine Eq.trans ?_ ((h (d.frame y) y).trans q)
  apply a
  intro j l
  change pad N F (restrictTo N F w) j = w j
  by_cases v : j ∈ F
  · exact padded _ v
  rw [pad,dif_neg v]
  exact (d.fixed y _ ((Finset.mem_union.mp l).resolve_right v)).symm

theorem Reynolds.erase_eq {ρ : Measure (Links N)} {ν : SignedMeasure (Links N)}
    (e : Reynolds N ρ ν) (d : SectionAt N E) (F : Finset (Plane.Edge N)) :
    seen ρ ν (erase d F ∘ restrictTo N (E ∪ F)) =
      seen ρ ν (restrictTo N (E ∪ F)) := by
  apply e.equivalent (restrict_cont _ _).measurable (erase_cont d F).measurable
  intro f
  let g := averaged N (f.pull (restrict_cont N (E ∪ F)).measurable)
  refine ⟨g.pull (pad_cont N F).measurable,?_⟩
  funext x
  exact after_erase d F (local_average f) (averaged_fixed _ _) x

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
