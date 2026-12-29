import StripCutWordBandEventL2WilsonDispGrid
/-! The four side sets have the required pairwise disjointness in a nonwrapping rectangle, including at corners. -/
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

lemma perpendicular (x y : Plane.Base N) (m n : ℕ) :
    Disjoint (side x 0 m) (side y 1 n) := by
  apply Finset.disjoint_left.mpr
  intro e p q
  obtain ⟨i,_,rfl⟩ := mem_image.mp p
  obtain ⟨j,_,a⟩ := mem_image.mp q
  exact (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.snd a)

lemma horizontal (x : Plane.Base N) (m : ℕ) (p : 0 < n) (q : n < (N 1).val) :
    Disjoint (side x 0 m) (side (advance 1 n x) 0 m) := by
  apply Finset.disjoint_left.mpr
  intro e a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,u⟩ := mem_image.mp b
  have z := congrArg (fun e : Plane.Edge N => e.1.2) u
  simp only [lineEdge,advance_x,advance_y] at z
  have d : (n : ZMod (N 1).val) = ↑(0:ℕ) := add_left_cancel (show
    x.2 + (n : ZMod (N 1).val) = x.2 + ↑(0:ℕ) by simpa using z)
  exact p.ne' (short_cast q (p.trans q) d)

lemma vertical (x : Plane.Base N) (n : ℕ) (p : 0 < m) (q : m < (N 0).val) :
    Disjoint (side x 1 n) (side (advance 0 m x) 1 n) := by
  apply Finset.disjoint_left.mpr
  intro e a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,u⟩ := mem_image.mp b
  have z := congrArg (fun e : Plane.Edge N => e.1.1) u
  simp only [lineEdge,advance_y,advance_x] at z
  have d : (m : ZMod (N 0).val) = ↑(0:ℕ) := add_left_cancel (show
    x.1 + (m : ZMod (N 0).val) = x.1 + ↑(0:ℕ) by simpa using z)
  exact p.ne' (short_cast q (p.trans q) d)

def boundary (x : Plane.Base N) (m n : ℕ) :=
  (side x 0 m ∪ side (advance 0 m x) 1 n) ∪
  (side x 1 n ∪ side (advance 1 n x) 0 m)

lemma split (x : Plane.Base N) (p : 0 < m) (a : m < (N 0).val)
    (q : 0 < n) (b : n < (N 1).val) :
    Disjoint (side x 0 m ∪ side (advance 0 m x) 1 n)
      (side x 1 n ∪ side (advance 1 n x) 0 m) := by
  rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨⟨perpendicular _ _ _ _,horizontal _ _ q b⟩,
    ⟨(vertical _ _ p a).symm,(perpendicular _ _ _ _).symm⟩⟩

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
