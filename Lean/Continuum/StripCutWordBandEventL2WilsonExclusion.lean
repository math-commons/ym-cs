import StripCutWordBandEventL2WilsonSparse
/-! Equivalent mass gap tests ranging from uniform control of all scalar trace moments to a single finite delay for each candidate lower rate and amplitude. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def Crossing (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i l b, exp (-m) < l → 0 < b → ∃ r : ℕ, ∃ᶠ a in atTop, ∃ᶠ t in atTop,
    fraction (pathSlope g k α R L P Q Z ψ φ i r a t) (b*l^(2*r)) < b*l^(2*r)

theorem crossing_iff :
    Crossing g k α R L P Q Z ψ φ m₀ ↔ ¬ Slow g k α R L P Q Z ψ φ m₀ := by
  unfold Crossing Slow
  simp only [not_exists,not_and,not_forall,not_eventually,not_le]

structure Exponential (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) (m : ℝ) : Prop where
  tables : Gap A m ↔ TraceCaps g k α R L P Q Z ψ φ m
  paths : Gap A m ↔ PathCaps g k α R L P Q Z ψ φ m
  rare : Gap A m ↔ Rare g k α R L P Q Z ψ φ m
  cofinal : Gap A m ↔ SparseTail g k α R L P Q Z ψ φ m
  finite : Gap A m ↔ Crossing g k α R L P Q Z ψ φ m
  failure : ¬ Gap A m ↔ Slow g k α R L P Q Z ψ φ m

theorem exponential (w : Scales α R g L ψ φ)
    (v : Late g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A Nat.succ)
    (u : ∀ s, T s (origin A 0) = origin A 0)
    (b : LinkTests g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A)
    (d : Tests g k (ribbon α R L P Q Z) ψ φ A) (p : 0 < m₀) :
    Exponential g k α R L P Q Z ψ φ A m₀ := by
  have y := failure_iff w v u d p
  have z := (not_congr y).symm.trans not_not
  have a := gap_trace w d p
  have f := fun h => trace_path w (a h)
  have l := rare_gap w b p
  exact ⟨⟨a,fun h => l (path_rare (trace_path w h))⟩,⟨f,fun h => l (path_rare h)⟩,
    ⟨fun h => path_rare (f h),l⟩,⟨fun h => caps_sparse (f h),fun h => z.mp (sparse_not_slow h)⟩,
    (crossing_iff.trans z).symm,y⟩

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
