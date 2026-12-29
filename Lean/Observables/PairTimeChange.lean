import PairTimeSigned

/-!
# Normalized time extension using the shorter reflected square
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding.PairTime
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open Quantize (hs hs_sub empty_hermitian empty_twice)


variable {q : ℕ}

lemma divide (A B C U V W Z : ℝ) (i : 0 < U) (j : 0 < V) (k : 0 < W)
    (b : (W*B-V*C)^2 ≤ (W^2*V+V^2*Z-2*W*V*W)*A^2) :
    (B/V-C/W)^2 ≤ U*U/V * (V*Z/W^2-1) * (A/U)^2 := by
  have h := (div_le_div_of_nonneg_right b (by positivity : 0 ≤ V^2*W^2))
  calc
    _ = (W*B-V*C)^2/(V^2*W^2) := by field_simp
    _ ≤ _ := h
    _ = _ := by field_simp; ring

theorem change (p : 0 ≤ β) (l a b : ℕ) (e : t = r+1+r) (g : u = r+1+s)
    (q : v = s+1+s) (f : Port a b r → ℂ) (c : Continuous f) :
    (square (count a b t t) β l (f ∘ left e) -
     square (count a b u u) β l (f ∘ left g))^2 ≤
    factor β l a b r r t * LengthChange.price β l a b t v *
      square (count a b r r) β l f ^ 2 := by
  have z : mass β l a b t v = mass β l a b u u := by
    unfold mass rect
    rw [show t+1+v+1 = u+1+u+1 by omega]
  have w := signed p l a b e g q f c (mass β l a b u u) (mass β l a b t t)
  rw [z] at w
  rw [squared p,squared p,squared p,Complex.div_ofReal_re,Complex.div_ofReal_re,
    Complex.div_ofReal_re,Padding.factor,LengthChange.price,z]
  exact divide _ _ _ _ _ _ _ (mass_pos p _ _ _ _) (mass_pos p _ _ _ _)
    (mass_pos p _ _ _ _) w

#print axioms divide
#print axioms change

end YMCS.Marked.Padding.PairTime
