import FlagEdit
/-!
# An invariant distance from bounded scalar measurements with arbitrary common factors
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N} {A B : Layer N i}

open LatticePaths
variable {G : Type} [Group G]

structure Test (G : Type) where
  read : G → ℂ
  bound : ∀ a, ‖read a‖ ≤ 1

namespace Test
variable (v : Test G) (f g h : G)
def dist := ⨆ p : G × G, ‖v.read (p.1*f*p.2) - v.read (p.1*g*p.2)‖

lemma detect (a b : G) : ‖v.read (a*f*b) - v.read (a*g*b)‖ ≤ v.dist f g := by
  have z : BddAbove (Set.range (fun p : G × G =>
      ‖v.read (p.1*f*p.2) - v.read (p.1*g*p.2)‖)) := by
    refine ⟨2,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (norm_sub_le _ _).trans ((add_le_add (v.bound _) (v.bound _)).trans_eq (by norm_num))
  exact le_ciSup z (a,b)

lemma detect_one : ‖v.read f - v.read g‖ ≤ v.dist f g := by
  simpa only [one_mul,mul_one] using v.detect f g 1 1

lemma left_le : v.dist (f*g) (f*h) ≤ v.dist g h :=
  ciSup_le fun p => by simpa only [mul_assoc] using v.detect g h (p.1*f) p.2

lemma right_le : v.dist (g*f) (h*f) ≤ v.dist g h :=
  ciSup_le fun p => by simpa only [mul_assoc] using v.detect g h p.1 (f*p.2)

lemma symmetric : v.dist f g = v.dist g f := by
  unfold dist
  congr 1
  funext p
  exact norm_sub_rev _ _

def metric : InvariantDistance G where
  d := v.dist
  zero _ := by simp [dist]
  triangle a b c := ciSup_le fun p =>
    (norm_sub_le_norm_sub_add_norm_sub _ (v.read (p.1*b*p.2)) _).trans
      (add_le_add (v.detect a b _ _) (v.detect b c _ _))
  left a b c := le_antisymm (v.left_le _ _ _) (by
    simpa using v.left_le a⁻¹ (a*b) (a*c))
  right a b c := le_antisymm (v.right_le _ _ _) (by
    simpa using v.right_le a⁻¹ (b*a) (c*a))

#print axioms detect
#print axioms detect_one
#print axioms symmetric
#print axioms metric
end Test

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
