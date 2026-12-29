import FusionCluster
/-!
# Conditional gap from one prescribed thin geometry and local pair separation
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

open LocalPair
variable {α : Type} {U : Filter α} [U.NeBot] {D : α → ℝ} {z : ℂ}
variable {A : α → Lines Unit}

theorem gap_at (o : 0 < r) (h : ThinDisk.test l r ∨ ThinDisk.wallTest l r)
    (a : z ≠ 0) (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x)
    (q : Tendsto (fun x => (D x:ℂ)^6 * two l c (D x)) U (𝓝 z))
    (b : Clusters U l c D) : GapAt l r :=
  ThinDisk.gap o h (cluster_signal a d p q b)

theorem gap_from_pair (o : 0 < l)
    (h : ThinDisk.test l (2*l) ∨ ThinDisk.wallTest l (2*l))
    (a : z ≠ 0) (d : Tendsto D U (𝓝 0))
    (p : ∀ᶠ x in U, 0 < D x) (q : PairComparison U l c D A z)
    (b : Clusters U l c D) : GapAt l (2*l) :=
  ThinDisk.level o h (from_pair a d p q b)

#print axioms gap_at
#print axioms gap_from_pair

end YMCS.Marked.FiniteLevel.MixedUV
