import StripCutWordBandEventL2Erase
/-! A forest and one additional oriented link carry exactly as much information as a single group element obtained by fixing the forest. -/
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

def chord (d : SectionAt N E) (j : Plane.Edge N) (x : Links N) : SU :=
  erase d {j} (restrictTo N (E ∪ {j}) x) ⟨j,mem_singleton_self j⟩

lemma chord_cont (d : SectionAt N E) (j : Plane.Edge N) :
    Continuous (chord d j) :=
  (continuous_apply (⟨j,mem_singleton_self j⟩ : {i // i ∈ ({j} : Finset _)})).comp
    ((erase_cont d {j}).comp (restrict_cont N (E ∪ {j})))

lemma encode_chord (d : SectionAt N E) (j : Plane.Edge N) :
    (fun x : SU => fun _ : {i // i ∈ ({j} : Finset _)} => x) ∘ chord d j =
      erase d {j} ∘ restrictTo N (E ∪ {j}) := by
  funext x i
  have q : i = ⟨j,mem_singleton_self j⟩ := Subtype.ext (mem_singleton.mp i.property)
  rw [q]
  rfl

set_option maxHeartbeats 900000 in
theorem Reynolds.one {ρ : Measure (Links N)} {ν : SignedMeasure (Links N)}
    (e : Reynolds N ρ ν) (d : SectionAt N E) (j : Plane.Edge N) :
    seen ρ ν (chord d j) = seen ρ ν (restrictTo N (E ∪ {j})) := by
  rw [← e.erase_eq d {j}]
  have l := ((erase_cont d {j}).comp (restrict_cont N (E ∪ {j}))).measurable
  have y : Measurable (fun b : Block N {j} => b ⟨j,mem_singleton_self j⟩) :=
    measurable_pi_apply _
  have t : Measurable (erase d {j} ∘ restrictTo N (E ∪ {j})) := l
  refine le_antisymm (e.valid.process t y) ?_
  rw [← encode_chord]
  have q : Measurable (fun x : SU => fun _ : {i // i ∈ ({j} : Finset _)} => x) :=
    measurable_pi_lambda _ fun _ => measurable_id
  exact e.valid.process (chord_cont d j).measurable q

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
