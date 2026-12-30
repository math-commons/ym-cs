import WOffsetProjection
/-! Recover a line average by shrinking only the normal coordinate. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

namespace Projection
variable (J : Projection) {D : ∀ i, Plane.Base (M i) → ℂ} {F : UnitAddCircle → ℂ}

def radius (i : ℕ) := 1/((i:ℝ)+1)
lemma radius_pos (i : ℕ) : 0 < radius i := by unfold radius;positivity

def ramp (i : ℕ) (x : UnitAddCircle) := max 0 (1-dist x 0/radius i)

lemma ramp_cont (i : ℕ) : Continuous (ramp i) := by unfold ramp;fun_prop

def flap (i : ℕ) : Bump := ⟨fun x => ramp i (J.normal x),
  (ramp_cont _).comp J.normal_cont,fun _ => le_max_left _ _,
  fun _ => max_le zero_le_one
    (sub_le_self _ (div_nonneg dist_nonneg (radius_pos i).le))⟩

lemma flap_mass (i : ℕ) : 0 < (J.flap i).mass := by
  apply (J.flap i).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (J.flap i).nonneg (x:=0)
  simp [flap,ramp,vanish]

lemma flap_zero (v : ∀ i, Plane.Base (M i)) (p : ∀ i, weight (J.flap i) _ (v i) ≠ 0) :
    Tendsto (fun i => J.normal (chart _ (v i))) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  refine le_of_not_gt fun n => p i ?_
  have g : 1 ≤ dist (J.normal (chart _ (v i))) 0 / radius i :=
    (one_le_div (radius_pos i)).mpr n.le
  simp only [weight,Bump.price,flap,ramp,max_eq_left (sub_nonpos.mpr g),zero_div]

theorem weak_line (m : RefinesSpace M) (w : WeakZero M D) (c : Continuous F) (k : ℕ) :
    Tendsto (fun i => ∑ y, (weight (J.flap k) (M i) y:ℂ) * J.line F (D i) y) atTop
      (𝓝 0) := by
  have a := w (fun x => (ramp k (J.normal x):ℂ) * F (J.side x))
    ((Complex.continuous_ofReal.comp ((ramp_cont k).comp J.normal_cont)).mul (c.comp J.side_cont))
  have h := a.div ((J.flap k).mass_limit m).ofReal
    (Complex.ofReal_ne_zero.mpr (J.flap_mass k).ne')
  rw [zero_div] at h
  refine h.congr fun i => ?_
  rw [Pi.div_apply,← integrate_line J (fun x => (ramp k x:ℂ)) F,probeSum,sum_div]
  apply sum_congr rfl
  intro y _
  simp only [weight,Bump.price,flap,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

end Projection
#print axioms Projection.weak_line
#print axioms Projection.flap_zero

end YMCS.Torus.WilsonLoop.Time.Separation
