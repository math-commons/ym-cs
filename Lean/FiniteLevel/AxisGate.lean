import AxisSignal
/-!
# A conditional gap from finite axial Gaussian comparisons on a single cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

variable {α : Type} {U : Filter α} [U.NeBot] {D : α → ℝ}

def AxialTests (U : Filter α) (l : ℕ) (c : Free.Span) (D : α → ℝ) :=
  Axial.FiniteTests U D (fun x => (D x:ℂ)^6 * two l c (D x))
    (fun x => (D x:ℂ)^48 * sixteen l c (D x))

omit [U.NeBot] in
theorem AxialTests.bounds (a : AxialTests U l c D) (p : ∀ᶠ x in U, 0 < D x) :
    (∀ᶠ x in U, Axial.threshold/2 ≤ ‖(D x:ℂ)^6 * two l c (D x)‖) ∧
    Clusters U l c D :=
  ⟨Axial.FiniteTests.lower a p,Packets.clusters (Axial.FiniteTests.realized a)⟩

theorem AxialTests.signal (a : AxialTests U l c D)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : LocalPair.signal l c 2 :=
  lower_signal (half_pos Axial.threshold_pos) d p (a.bounds p).1 (a.bounds p).2

theorem AxialTests.gap (a : AxialTests U l c D) (o : 0 < r)
    (h : ThinDisk.test l r ∨ ThinDisk.wallTest l r)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l r :=
  ThinDisk.gap o h (a.signal d p)

theorem AxialTests.level (a : AxialTests U l c D) (o : 0 < l)
    (h : ThinDisk.test l (2*l) ∨ ThinDisk.wallTest l (2*l))
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l (2*l) :=
  ThinDisk.level o h (a.signal d p)

#print axioms AxialTests.bounds
#print axioms AxialTests.signal
#print axioms AxialTests.gap
#print axioms AxialTests.level

end YMCS.Marked.FiniteLevel.MixedUV
