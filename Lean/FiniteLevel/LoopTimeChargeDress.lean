import LoopTimeChargeLink
/-!
# Splitting a positive spatial weight without any equivariance hypothesis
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

variable {X G : Type} {D : X × G → Matrix I J ℂ}
    {M : X → Mat J} [DecidableEq J]
open Wall (root root_mul root_adj root_smooth)

def dress (D : X × G → Matrix I J ℂ) (M : X → Mat J) (z : X × G) :=
  D z * root (M z.1)

omit [Fintype I] in
lemma dress_cont [TopologicalSpace G] [TopologicalSpace X] (a : Continuous D)
    (m : Continuous M) (p : ∀ x, (M x).PosSemidef) : Continuous (dress D M) :=
  a.matrix_mul ((root_smooth m p).comp continuous_fst)

variable [Group X] [Group G]

lemma dress_cov (c : Covariant (up X G) D) (M : X → Mat J) :
    Covariant (up X G) (dress D M) := by
  intro g x y
  simp only [dress,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (D (up X G g*x))ᴴ,c g x y]
  simp only [up_apply]

omit [Fintype I] in
lemma dress_panel (D : X × G → Matrix I J ℂ) (p : ∀ x, (M x).PosSemidef)
    (g : G) (z : X × G) :
    panel (up X G) (dress D M) g z = D z * M z.1 * (D (z.1,g*z.2))ᴴ := by
  simp only [panel,dress,up_apply,conjTranspose_mul,root_adj,Matrix.mul_assoc,
    ← Matrix.mul_assoc (root (M z.1)),root_mul (p z.1)]

end Charge

#print axioms Charge.dress_cont
#print axioms Charge.dress_cov
#print axioms Charge.dress_panel

end YMCS.Torus.WilsonLoop.Time
