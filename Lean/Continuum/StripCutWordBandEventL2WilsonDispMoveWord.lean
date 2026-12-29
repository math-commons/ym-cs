import StripCutWordBandEventL2WilsonDispMovePlane
/-! Every spatial slice in the two words may be translated by a common displacement in the periodic signed regulator. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

def shifted (z : Plane.Base N) (f : Mask (Links N)) : Mask (Links N) :=
  f.pull (shift_cont z).measurable

lemma slide_fieldWord (z : Plane.Base N) (e : (N 2).val = span d m n + 1)
    (u v : Tape (Links N) d) (U : Field N) :
    (fieldWord e u v).f (slide (Plane.join z 0) U) =
    (fieldWord e (shifted z ∘ u) (shifted z ∘ v)).f U := by
  simp only [positions,slide_links]
  rfl

theorem slide_words (z : Plane.Base (dim 1 A B)) (β : ℝ) (k : ℤ)
    (u v : Word A B d) (m n : ℕ) :
    entryWord β k u v m n =
      entryWord β k (shifted z ∘ u) (shifted z ∘ v) m n := by
  let e := (height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)
  exact slide_expected _ β k _ _ (slide_fieldWord (N:=dim (size d (m+1) (n+1)) A B) z e u v)

theorem slide_marked (z : Plane.Base (dim 1 A B)) (β : ℝ) (k : ℤ)
    (f : SliceTest A B) (m n : ℕ) :
    marked β k f m n = marked β k (shifted z f) m n := by
  exact congrArg Complex.re (slide_words z β k (single A B f) (blank A B 0) m n)

end Spatial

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
