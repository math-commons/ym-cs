import LoopTimeChargeRepresentation
/-!
# Covariance of a rotated scalar feature with spin degrees of freedom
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

variable {X G : Type} [Group X] [Group G]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}

def up (X : Type) [Group X] (G : Type) [Group G] : G →* X × G where
  toFun g := (1,g)
  map_one' := rfl
  map_mul' g h := by simp

lemma up_apply (a : G) (z : X × G) :
    up X G a * z = (z.1,a*z.2) := by cases z; simp [up,Prod.mk_mul_mk]

def raw (act : G → X → X) (φ : I → X → ℂ) (ρ : G → Mat J) (z : X × G) :=
  slice (fun i => φ i (act z.2 z.1)) (ρ z.2)

variable [TopologicalSpace G] [TopologicalSpace X]

lemma up_cont : Continuous (up X G) := continuous_const.prodMk continuous_id

omit [Group X] [Fintype I] in
lemma raw_cont (q : Rotation G J ρ) (c : Continuous act.uncurry)
    (a : ∀ i, Continuous (φ i)) : Continuous (raw act φ ρ) :=
  slice_cont (u:=fun i z => φ i (act z.2 z.1))
    (fun _ => (a _).comp (c.comp continuous_swap))
    ((continuous_matrix q.smooth).comp continuous_snd)

omit [TopologicalSpace X] in
lemma raw_cov (q : Rotation G J ρ)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y) :
    Covariant (up X G) (raw act φ ρ) := by
  intro g x y
  have k : (ρ (g*x.2))ᴴ * ρ (g*y.2) = (ρ x.2)ᴴ * ρ y.2 := by
    rw [q.inverse,← rep_mul q,q.inverse,← rep_mul q]
    simp [_root_.mul_inv_rev,mul_assoc]
  simp only [raw,up_apply,adj_slice,m,← d,s,k]

end Charge

#print axioms Charge.up_apply
#print axioms Charge.up_cont
#print axioms Charge.raw_cont
#print axioms Charge.raw_cov

end YMCS.Torus.WilsonLoop.Time
