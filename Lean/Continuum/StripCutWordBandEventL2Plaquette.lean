import StripCutWordBandEventL2Face
/-! At each site of a nondegenerate spatial grid, observing four links gives exactly the squared response seen by their SU(2) plaquette holonomy. -/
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

variable {N : Shape}

def unitFace (x : Plane.Base N) (a : 1 < (N 0).val) (b : 1 < (N 1).val) : Face N := by
  letI : Fact (1 < (N 0).val) := ⟨a⟩
  letI : Fact (1 < (N 1).val) := ⟨b⟩
  refine ⟨(x,0),(Plane.δ 0 x,1),(Plane.δ 1 x,0),(x,1),rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [src,dst,Plane.δ,Prod.ext_iff]

lemma Face.meas (Q : Face N) : Measurable Q.holonomy := by
  rw [← Q.holonomy_eq]
  exact (chord_cont _ _).measurable

theorem Reynolds.face {ρ : Measure (Links N)} {ν : SignedMeasure (Links N)}
    (e : Reynolds N ρ ν) (Q : Face N) :
    seen ρ ν (restrictTo N (Q.tree ∪ {Q.j})) = seen ρ ν Q.holonomy := by
  rw [← Q.holonomy_eq]
  exact (e.one _ _).symm

theorem Reynolds.face_limit {ρ : Measure (Links N)} {ν : SignedMeasure (Links N)}
    (e : Reynolds N ρ ν) (Q : Face N) (h : 0 ≤ c) :
    AllBins (ρ.map Q.holonomy) (ν.map Q.holonomy) c ↔
      seen ρ ν (restrictTo N (Q.tree ∪ {Q.j})) ≤ c := by
  rw [e.face Q]
  exact (e.valid.project Q.meas).1.partition h

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
