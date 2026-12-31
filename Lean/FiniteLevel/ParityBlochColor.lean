import ParityBlochInverse
/-!
# Color zero in the Lie algebra uses both fundamental colors
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

abbrev LinkField (L : ℕ+) := Point L → Axis → ℝ
def input (A : LinkField L) : (Point L × Axis) × Axis → ℝ :=
  fun j => if (0:Axis) = j.2 then A j.1.1 j.1.2 else 0

def charge (c : Color) : ℂ := if c = 0 then 1 else -1
def factor (c d : Color) : ℂ := if c = d then charge c else 0
def component (A : LinkField L) (i : Axis) (x : Point L) := (A x i:ℂ)

lemma algebra_input (A : LinkField L) (i : Axis) (x : Point L) (c d : Color) :
    Vacuum.algebra (fun j => input A ((x,i),j)) c d =
      factor c d * (Complex.I * component A i x) := by
  fin_cases c <;> fin_cases d <;>
    norm_num [Vacuum.algebra,input,component,factor,charge,show (0:Axis) ≠ 2 by decide]

lemma forward_input (A : LinkField L) (i : Axis) (x y : Point L) (c d : Color) :
    forward (input A) i x y c d =
      factor c d * (Complex.I * edge i (component A i) x y) := by
  rw [forward,edge,algebra_input]
  split <;> ring

lemma reverse_input (A : LinkField L) (i : Axis) (x y : Point L) (c d : Color) :
    star (forward (input A) i y x d c) =
      factor c d * (-Complex.I * edge i (component A i) y x) := by
  have h : star (factor d c) = factor c d := by
    by_cases e : c = d
    · subst d
      simp [factor,charge,apply_ite star]
    simp [factor,e,Ne.symm e]
  have f : star (edge i (component A i) y x) = edge i (component A i) y x := by
    simp [edge,component,apply_ite star,star_mul',WilsonFree.sign_star]
  rw [forward_input,star_mul',h,star_mul',f,Complex.star_def,Complex.conj_I]

def leg (A : LinkField L) (i : Axis) (s t : Spin) (x y : Point L) :=
  minus i s t * (Complex.I * edge i (component A i) x y) +
    plus i s t * (-Complex.I * edge i (component A i) y x)

theorem directed_input (A : LinkField L) (i : Axis) (x y : Point L) (c d : Color)
    (s t : Spin) : directed (input A) i (x,c,s) (y,d,t) = factor c d * leg A i s t x y := by
  unfold directed leg minus plus
  rw [reverse_input,forward_input]
  ring

def amplitude (A : LinkField L) (p r : Grid L) (i : Axis) :=
  coeff p r (component A i) * offset (q p) (q r) i

theorem leg_transfer (A : LinkField L) (p r : Grid L) (i : Axis) (s t : Spin) :
    -element p r (leg A i s t) = amplitude A p r i *
      YMCS.Terminal.Band.vertex (middle (q p) (q r)) i s t := by
  unfold leg
  rw [element_add,element_scale,element_scale,element_scale,element_scale,edge_forward,
    edge_back,amplitude,mul_assoc,← link_spin]
  ring

#print axioms algebra_input
#print axioms directed_input
#print axioms leg_transfer
end YMCS.Curvature.Block.Wilson.Bloch
end
