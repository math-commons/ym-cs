import PulseCircle
/-!
# Read the one-step rotation in the undressed matrix product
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {X G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    [DecidableEq I] [DecidableEq J] {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}
variable (q : Rotation G J ρ)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y)
include q m s d

omit [DecidableEq I] [DecidableEq J] in
lemma plain (a b : G) (x y : X) :
    (raw act φ ρ (y,b))ᴴ * raw act φ ρ (x,a) =
      K y (act (a⁻¹*b)⁻¹ x) • ρ (a⁻¹*b)⁻¹ := by
  have k := s b y (act (a⁻¹*b)⁻¹ x)
  rw [← m,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left] at k
  rw [raw,raw,adj_slice,← d,q.inverse,← rep_mul q,k,_root_.mul_inv_rev,inv_inv]

lemma joined_raw (M : X → Mat J) (r : G) (x : Rows X n) (h : Rows G n) (g : G) :
    joined (raw act φ ρ) (repeatMat I (ρ r⁻¹)) x h g M =
      kernel act K x (between h g) * spin ρ M x (kick r (h 0) (between h g)) := by
  have w (i : Fin (n+1)) (y z : X) :
      (raw act φ ρ (y,updated h g i))ᴴ * (if i = 0 then repeatMat I (ρ r⁻¹) else 1) *
      raw act φ ρ (z,h i) = K y (act (between h g i)⁻¹ z) •
        ρ (kick r (h 0) (between h g) i)⁻¹ := by
    by_cases e : i = 0
    · subst i
      rw [if_pos rfl,raw_step q m s d,updated,inv_mul_cancel_left,kick,if_pos rfl]
    rw [if_neg e,Matrix.mul_one,plain q m s d,updated,inv_mul_cancel_left,kick,if_neg e]
  unfold joined
  simp_rw [← Matrix.mul_assoc _ (raw act φ ρ _) _,w,smul_mul_assoc]
  rw [product_smul,trace_smul]
  rfl

#print axioms plain
#print axioms joined_raw

end Pulse
end YMCS.Torus.WilsonLoop.Time
