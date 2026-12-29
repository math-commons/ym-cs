import PeakBallMask
/-!
# For a short translation the commutator costs only the local norm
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
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}

def crossing (h : ℝ) (o : Site M) (R : ℝ) (y : Site M) (w : Uniform M) :=
  slide y (mask h o R w) - mask h o R (slide y w)

lemma Hops.radial_change (e : Hops h z y) (hh : 0 < h) (o x : Site M) :
    |radius h o (x+y) - radius h o x| ≤ 2*z := by
  have p := e.distance (radius_radial hh o) x
  have q₀ := e.neg.distance (radius_radial hh o) (x+y)
  rw [add_neg_cancel_right] at q₀
  exact abs_le.mpr ⟨by linarith only [q₀],by linarith only [p]⟩

theorem Hops.nearby (e : Hops h z y) (hh : 0 < h) (hz : 0 ≤ z)
    (hr : h ≤ r) (a : r ≤ R) (small : z ≤ r) (o : Site M) (w : Uniform M) :
    whole h (crossing h o R y w) ≤ (2*z/r)*localNorm h o (2*R+2*r) w := by
  have rp := hh.trans_le hr
  have p := rp.trans_le a
  rw [← whole_inside hh,← whole_slide hh y (inside _ _ w)]
  apply whole_bound hh (by positivity)
  intro x
  have d := e.radial_change hh o x
  rw [crossing,Pi.sub_apply,slide,mask_at,mask_at,slide,← sub_smul,norm_smul,
    Real.norm_eq_abs,slide,inside_at]
  split
  · exact mul_le_mul_of_nonneg_right ((ramp_lip p d).trans
      (div_le_div_of_nonneg_left (by positivity) rp a)) (norm_nonneg _)
  rename_i v
  have b : 2*R ≤ radius h o (x+y) := by linarith only [v,rp]
  have c₁ : 2*R ≤ radius h o x := by linarith only [v,small,(abs_le.mp d).2]
  rw [ramp_zero p b,ramp_zero p c₁]
  simp

#print axioms Hops.radial_change
#print axioms Hops.nearby

end YMCS.Peak.Lattice
