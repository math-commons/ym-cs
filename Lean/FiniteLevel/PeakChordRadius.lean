import PeakChordPolar
/-!
# Normalization costs a quadratic loss in the length of the chord
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}

lemma segment_polar (g f : SU) (t : ℝ) :
    star (segmentQ g f t) * segmentQ g f t = (‖segmentQ g f t‖^2) • (1:Block) := by
  have expand (Y : Block) (a : ℝ) (v : SU) (e : Y = a • v.val) :
      star Y * Y = (a^2) • (1:Block) := by
    have u : star v.val * v.val = 1 := Torus.inv_mul v
    rw [e,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,u,smul_smul,sq]
  exact expand _ _ _ (chord_read g f t)

lemma segment_identity (g f : SU) (t : ℝ) :
    star (segmentQ g f t) * segmentQ g f t =
      1 - (t*(1-t)) • (star (f.val-g.val)*(f.val-g.val)) := by
  have u : star g.val * g.val = 1 := Torus.inv_mul g
  have v : star f.val * f.val = 1 := Torus.inv_mul f
  simp only [segmentQ,star_add,star_sub,star_smul,star_trivial,mul_add,add_mul,
    smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,u,v]
  module

#print axioms segment_polar
#print axioms segment_identity

end YMCS.Peak.Lattice
