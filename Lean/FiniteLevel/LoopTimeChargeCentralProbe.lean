import LoopTimeChargeCentral
/-!
# Central-plane dependence of the first pair of columns and both winding probes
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable (x : Base N)

def centralProbe (y : Base N) (m : ℕ) (β t : ℝ) (a : Line N) (U : Field N) :=
  chargedPair x y m (loop e (U,a)) *
    (spoke e x β t (x,0) (U,a) * spoke e x β t (previous x 0,0) (U,a))

lemma centralProbe_cont (y : Base N) (m : ℕ) (β t : ℝ) (a : Line N) :
    Continuous (centralProbe e x y m β t a) :=
  ((((pair_pos x y m).cont.comp (loop_cont e)).mul
    ((spoke_cont e x β t (x,0)).mul (spoke_cont e x β t (previous x 0,0)))).comp
      (continuous_id.prodMk continuous_const))

lemma centralProbe_bound (d : NoSelf N) (p : 0 ≤ β) (y : Base N) (m : ℕ) (t : ℝ)
    (a : Line N) (U : Field N) : ‖centralProbe e x y m β t a U‖ ≤ 1 := by
  rw [centralProbe,norm_mul,norm_mul]
  exact mul_le_one₀ (pair_bound _ _ _ _) (by positivity)
    (mul_le_one₀ (spoke_bound e x d p _ _ _) (norm_nonneg _) (spoke_bound e x d p _ _ _))

lemma centralProbe_wall {r : ℕ} (q : (N 1).val = endIndex r + 1)
    {y : Base N} (w : y.2 = x.2) (m : ℕ) (β t : ℝ) (a : Line N) :
    OnWall (central x q) (centralProbe e x y m β t a) := by
  intro B U V
  have u (z : Base N) (h : z.2 = x.2) :=
    wall_tracks e x q B U V (y:=z) h
  have f (z : Base N) (h : z.2 = x.2) :=
    spoke_eq e β t a (i:=(z,0)) (u x rfl) (u z h) (u (δ 0 z) h)
      (wall_cross e x q B U V h)
  rw [centralProbe,centralProbe,pair_eq e m a (u x rfl) (u y w),f x rfl,f (previous x 0) rfl]

end Charge

#print axioms Charge.centralProbe_cont
#print axioms Charge.centralProbe_bound
#print axioms Charge.centralProbe_wall

end YMCS.Torus.WilsonLoop.Time
