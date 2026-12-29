import LoopTimeChargeMonomial
/-!
# Positive residual at a single winding site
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

lemma PositiveType.pull {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] {f : H → ℂ} (p : PositiveType f)
    (u : G →* H) (c : Continuous u) : PositiveType (fun g => f (u g)) := by
  obtain ⟨R,r,v,h,y⟩ := p
  refine ⟨R,r,fun i g => v i (u g),fun i => (h i).comp c,?_⟩
  intro a b
  dsimp only
  rw [map_mul,map_inv,y]

variable {S : Type}
def localPair (x : S) (m : ℕ) (h : SU) (g : S → SU) :=
  coincident (monomial m) h (g x)

lemma subtraction (x : S) (m : ℕ) (h : SU) :
    PositiveType (fun g => localPair x m h g - constantPiece (monomial m) (2^m) h) := by
  let u : (S → SU) →* SU := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  exact ((rated_monomial m).remove (by positivity) h).pull u (continuous_apply x)

lemma localPair_cont (x : S) (m : ℕ) :
    Continuous (fun z : SU × (S → SU) => localPair x m z.1 z.2) := by
  have d := monomial_cont m
  unfold localPair coincident
  fun_prop

end Charge

#print axioms Charge.PositiveType.pull
#print axioms Charge.subtraction
#print axioms Charge.localPair_cont

end YMCS.Torus.WilsonLoop.Time
