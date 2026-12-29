import PairTimePanel

/-!
# The two-point comparison before dividing by the signed partition functions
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

set_option maxHeartbeats 1200000 in
lemma signed (p : 0 ≤ β) (l a b : ℕ) (e : t = r+1+r) (g : u = r+1+s)
    (q : v = s+1+s) (f : Port a b r → ℂ) (c : Continuous f) (x y : ℝ) :
    (x * (rawNorm (count a b t t) β l (f ∘ left e)).re -
     y * (rawNorm (count a b u u) β l (f ∘ left g)).re)^2 ≤
    (x^2 * mass β l a b t t + y^2 * mass β l a b v v -
      2*x*y*mass β l a b t v) * (rawNorm (count a b r r) β l f).re^2 := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have k : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have z : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  have h₁ : Continuous (f ∘ left e) := c.comp (by unfold left; fun_prop)
  have h₂ : Continuous (f ∘ left g) := c.comp (by unfold left; fun_prop)
  have b₁ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b t t)) p l h₁.measurable (fun x => z (left e x)))
  have b₂ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b u u)) p l h₂.measurable (fun x => z (left g x)))
  have b₀ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b r r)) p l c.measurable z)
  have m (i k) : Tendsto (fun j => (total (rect a b i k) β j l).re) atTop
      (𝓝 (mass β l a b i k)) := (Complex.continuous_re.tendsto _).comp (charge_limit p _ _)
  apply le_of_tendsto_of_tendsto (((b₁.const_mul x).sub (b₂.const_mul y)).pow 2)
    (((((m t t).const_mul (x^2)).add ((m v v).const_mul (y^2))).sub
      ((m t v).const_mul (2*x*y))).mul (b₀.pow 2))
  obtain ⟨F,w,rfl⟩ := separate k c.measurable z
  exact .of_forall fun j => polynomial p j l a b e g q F w x y

#print axioms signed

end YMCS.Marked.Padding.PairTime
