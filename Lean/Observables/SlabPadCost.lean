import SlabPadRaw

/-!
# Thermal cost of extending a reflected word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}

def factor (β : ℝ) (l a b r s t : ℕ) :=
  mass β l a b r r * mass β l a b s s / mass β l a b t t

lemma mass_pos (v : 0 ≤ β) (l a b r : ℕ) : 0 < mass β l a b r r :=
  (strict_trace _ v _).2

lemma factor_pos (v : 0 ≤ β) (l a b r s t : ℕ) :
    0 < factor β l a b r s t :=
  div_pos (mul_pos (mass_pos v _ _ _ _) (mass_pos v _ _ _ _)) (mass_pos v _ _ _ _)

theorem square_pad (v : 0 ≤ β) (l a b : ℕ) (e : t = r+1+s)
    (f : Port a b r → ℂ) (c : Continuous f) :
    square (count a b t t) β l (f ∘ Strip.left e) ≤
      factor β l a b r s t * square (count a b r r) β l f := by
  have u := mass_pos v l a b t
  have q := mass_pos v l a b r
  rw [LengthChange.squared v, LengthChange.squared v, Complex.div_ofReal_re,
    Complex.div_ofReal_re,factor]
  refine (div_le_div_of_nonneg_right (signed_pad v l a b e f c) u.le).trans_eq ?_
  field_simp

lemma square_identify (β : ℝ) (l : ℕ) (e : Cut N r)
    (f : Plane.Interior N r → ℂ) (F : Field N → ℂ)
    (z : ∀ U, f (early e U) = F U) :
    square e β l f = (innerRP β l F F).re := by
  simp only [square,innerRP,← patch_reflection e,z]

lemma mean_sq (v : 0 ≤ β) (k : ℤ) (e : Cut N r)
    (G : Field N → ℂ) (h : Early e G) :
    ‖expectation β k G‖ ^ 2 ≤ (innerRP β k G G).re := by
  have c : Early e (fun _ => (1:ℂ)) := ⟨continuous_const,fun _ => rfl⟩
  have a := pow_le_pow_left₀ (norm_nonneg _) (rp_schwarz v k h c) 2
  rw [mul_pow,h.square v k,c.square v k] at a
  simpa [innerRP,normalized v] using a

#print axioms mass_pos
#print axioms factor_pos
#print axioms square_pad
#print axioms square_identify
#print axioms mean_sq

end YMCS.Marked.Padding
