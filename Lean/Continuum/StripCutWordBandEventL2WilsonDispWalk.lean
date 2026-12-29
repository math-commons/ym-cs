import StripCutWordBandEventL2WilsonDispSmear
/-! A straight run with no repeated base edges uses each of its edges exactly once. -/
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

open Function

def lineEdge (x : Plane.Base N) (a : Fin 2) (i : ℕ) : Plane.Edge N := (advance a i x,a)

def side (x : Plane.Base N) (a : Fin 2) (m : ℕ) := (Finset.range m).image (lineEdge x a)

lemma walk_free {a : Fin 2} (h : e ∉ side x a m) : Avoids (fun X => walk X a x m) e := by
  induction m with
  | zero => intro X v; rfl
  | succ m ih =>
    rw [side,range_add_one,image_insert,mem_insert,not_or] at h
    intro X v
    change walk (update X e v) a x m * (update X e v) (lineEdge x a m) =
      walk X a x m * X (lineEdge x a m)
    exact congrArg₂ (· * ·) (ih h.2 X v) (update_of_ne (Ne.symm h.1) v X)

lemma straight_once {a : Fin 2}
    (h : Set.InjOn (lineEdge x a) (↑(Finset.range m))) (q : e ∈ side x a m) :
    Once (fun X => walk X a x m) e := by
  induction m with
  | zero => simp [side] at q
  | succ m ih =>
    have u := Finset.range_mono (Nat.le_succ m)
    change Once (fun X => walk X a x m * X (lineEdge x a m)) e
    by_cases p : e = lineEdge x a m
    · subst e
      have b : lineEdge x a m ∉ side x a m := by
        intro f
        obtain ⟨j,y,z⟩ := mem_image.mp f
        exact (mem_range.mp y).ne (h (u y) (mem_range.mpr (Nat.lt_succ_self m)) z)
      exact (edge _).left (walk_free b)
    · rw [side,range_add_one,image_insert,mem_insert] at q
      have b := ih (h.mono u) (q.resolve_left p)
      exact b.right (fun X v => update_of_ne (Ne.symm p) v X)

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
