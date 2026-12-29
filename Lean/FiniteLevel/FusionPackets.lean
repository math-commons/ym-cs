import SeparatedLimit
/-!
# The signed packet hypotheses imply the one-cube criterion and the conditional gap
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

open XJ.Match.Compatible.Separated
variable {α : Type} {U : Filter α} [U.NeBot] {D : α → ℝ} {z : ℂ}
variable {A : α → Lines Unit}

def Packets (U : Filter α) (l : ℕ) (c : Free.Span) (D : α → ℝ) :=
  Realized 8 U (fun x => (D x:ℂ)^6 * two l c (D x))
    (fun x => (D x:ℂ)^48 * sixteen l c (D x))

omit [U.NeBot] in
theorem Packets.clusters (a : Packets U l c D) : Clusters U l c D :=
  Realized.tendsto a le_rfl

theorem Packets.signal (a : Packets U l c D) (ne : z ≠ 0) (d : Tendsto D U (𝓝 0))
    (p : ∀ᶠ x in U, 0 < D x)
    (q : Tendsto (fun x => (D x:ℂ)^6 * two l c (D x)) U (𝓝 z)) : LocalPair.signal l c 2 :=
  cluster_signal ne d p q a.clusters

theorem Packets.gap (a : Packets U l c D) (o : 0 < r)
    (h : ThinDisk.test l r ∨ ThinDisk.wallTest l r) (ne : z ≠ 0)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x)
    (q : Tendsto (fun x => (D x:ℂ)^6 * two l c (D x)) U (𝓝 z)) : GapAt l r :=
  gap_at o h ne d p q a.clusters

theorem Packets.level (a : Packets U l c D) (o : 0 < l)
    (h : ThinDisk.test l (2*l) ∨ ThinDisk.wallTest l (2*l)) (ne : z ≠ 0)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) (q : PairComparison U l c D A z) :
    GapAt l (2*l) :=
  gap_from_pair o h ne d p q a.clusters

#print axioms Packets.clusters
#print axioms Packets.signal
#print axioms Packets.gap
#print axioms Packets.level

end YMCS.Marked.FiniteLevel.MixedUV
