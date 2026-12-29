import PeakLocalQuad
/-!
# Explicit boundary cost for the entire trial triple
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}

lemma Radial.prior (f : Radial ρ h) (x : Site M) (i : Axis) :
    |ρ (Lattice.prior x i)-ρ x| ≤ h := by
  have a := f.step (Lattice.prior x i) i
  rw [show Torus.step (Lattice.prior x i) i = x from sub_add_cancel x (Prediction.d M i),
    abs_sub_comm] at a
  exact a

lemma Quad.pair (g : Quad ρ h R (3*geo R N) c F) (hh : 0 < h) (hr : h ≤ R)
    (hn : 0 < N) (f : Radial ρ h) (i j : Axis) :
    h^3 * (∑ x, ((plus (shade ρ R N) h x i)^2 * ‖F j (Torus.step x i)‖^2 +
      (minus (shade ρ R N) h x i)^2 * ‖F j (prior x i)‖^2)) ≤ 18*c/N := by
  rw [sum_add_distrib,mul_add]
  have a := g.edge hh hr hn j (Equiv.addRight (Prediction.d M i)) (fun x => f.step x i)
  have b := g.edge hh hr hn j (Equiv.subRight (Prediction.d M i)) (fun x => f.prior x i)
  exact (add_le_add a b).trans_eq (by ring)

theorem Quad.boundary (g : Quad ρ h R (3*geo R N) c F) (hh : 0 < h) (hr : h ≤ R)
    (hn : 0 < N) (f : Radial ρ h) :
    h^3 * loss (shade ρ R N) h F ≤ 162*c/N := by
  unfold loss leak
  rw [sum_comm,mul_sum]
  refine le_trans (b:=∑ _i : Axis, ∑ _j : Axis, 18*c/N) ?_ (by simp [Axis]; ring_nf; exact le_rfl)
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => g.pair hh hr hn f i j

#print axioms Quad.boundary

end YMCS.Peak.Lattice
