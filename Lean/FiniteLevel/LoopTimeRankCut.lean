import LoopTimeRankStrip
/-!
# An exact finite rank inequality for mixed port tests
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

open LengthChange (rect Port square)
open Padding (blend RankTest central)
open InfiniteBox (quad)

def gram (β : ℝ) (l : ℕ) (G : Fin m → Field N → ℂ) (x y : Fin m) :=
  XJ.innerRP β l (G x) (G y)

lemma as_quad (β : ℝ) (l : ℕ) (e : XJ.Cut N r)
    (F : Fin m → Plane.Interior N r → ℂ) (G : Fin m → Field N → ℂ)
    (c : ∀ j, Continuous (G j)) (h : ∀ j U, F j (Plane.early e U) = G j U) :
    (fun z => square e β l (blend F z)) = InfiniteBox.quad (gram β l G) := by
  funext z
  have q (U) : blend F z (Plane.early e U) = blend G z U :=
    sum_congr rfl fun i _ => congrArg _ (h i U)
  exact (Padding.square_identify β l _ _ _ q).trans (InfiniteBox.inner_blend β l G c z)

lemma cut_rank {a b s t : ℕ} {β δ : ℝ} (p : 0 ≤ β) (y : 0 < δ) (q : 0 < m)
    (l : ℕ) (k : s = r+1+r) (e : t = r+1+(r+1+r)) (F : Fin m → Port a b r → ℂ)
    (G : Fin m → Field (rect a b r r) → ℂ) (H : Fin m → Field (rect a b t t) → ℂ)
    (cf : ∀ j, Continuous (F j)) (cg : ∀ j, Continuous (G j)) (ch : ∀ j, Continuous (H j))
    (v : ∀ j, Placed e (F j) (G j) (H j)) :
    RankTest m δ (Padding.factor β l a b r r s) (Padding.factor β l a b r s t)
      (LengthChange.price β l a b r s) (InfiniteBox.quad (gram β l H)) (InfiniteBox.quad (gram β l G)) := by
  rw [← as_quad β l (LengthChange.count a b r r) F G cg (fun j => (v j).1),
    ← as_quad β l (LengthChange.count a b t t) (central e F) H ch (fun j => (v j).2)]
  exact Padding.square_rank p q l a b k e F cf y

end Rank
end Mixed

#print axioms Mixed.Rank.as_quad
#print axioms Mixed.Rank.cut_rank

end YMCS.Torus.WilsonLoop.Time
