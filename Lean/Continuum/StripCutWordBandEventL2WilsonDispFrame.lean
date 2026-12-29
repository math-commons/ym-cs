import StripCutWordBandEventL2WilsonDispSides
/-! For strictly positive lengths below the spatial periods, all 2m+2n perimeter edges can be averaged separately. -/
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

structure Run (F : Links N → SU) (E : Finset (Plane.Edge N)) : Prop where
  hit : ∀ e ∈ E, Once F e
  free : ∀ e, e ∉ E → Avoids F e

variable {F G : Links N → SU} {E S : Finset (Plane.Edge N)}

lemma Run.inv (a : Run F E) : Run (fun X => (F X)⁻¹) E :=
  ⟨fun i h => (a.hit i h).inv,fun i h => (a.free i h).inv⟩

lemma Run.mul (a : Run F E) (b : Run G S) (q : Disjoint E S) :
    Run (fun X => F X * G X) (E ∪ S) := by
  constructor
  · intro i u
    rcases mem_union.mp u with p|p
    · exact (a.hit i p).right (b.free i (Finset.disjoint_left.mp q p))
    exact (b.hit i p).left (a.free i (Finset.disjoint_left.mp q.symm p))
  intro i u
  rw [mem_union,not_or] at u
  exact (a.free i u.1).mul (b.free i u.2)

lemma run_x (x : Plane.Base N) (a : m < (N 0).val) :
    Run (fun X => walk X 0 x m) (side x 0 m) :=
  ⟨fun _ => straight_once (inject_x x a),fun _ => walk_free⟩

lemma run_y (x : Plane.Base N) (b : n < (N 1).val) :
    Run (fun X => walk X 1 x n) (side x 1 n) :=
  ⟨fun _ => straight_once (inject_y x b),fun _ => walk_free⟩

theorem usable_boundary (x : Plane.Base N) (p : 0 < m) (a : m < (N 0).val)
    (q : 0 < n) (b : n < (N 1).val) : Usable x m n (boundary x m n) := by
  have u := (run_x x a).mul (run_y (advance 0 m x) b) (perpendicular _ _ _ _)
  have v := (run_y x b).mul (run_x (advance 1 n x) a) (perpendicular _ _ _ _).symm
  exact (u.mul v.inv (split x p a q b)).hit

theorem count (x : Plane.Base N) (p : 0 < m) (a : m < (N 0).val)
    (q : 0 < n) (b : n < (N 1).val) : (boundary x m n).card = 2*m+2*n := by
  have s (y : Plane.Base N) : (side y 0 m).card = m := by
    rw [side,Finset.card_image_of_injOn (inject_x y a),card_range]
  have t (y : Plane.Base N) : (side y 1 n).card = n := by
    rw [side,Finset.card_image_of_injOn (inject_y y b),card_range]
  rw [boundary,card_union_of_disjoint (split x p a q b),
    card_union_of_disjoint (perpendicular _ _ _ _),
    card_union_of_disjoint (perpendicular _ _ _ _).symm,s,s,t,t]
  omega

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
