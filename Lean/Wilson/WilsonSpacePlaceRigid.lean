import WilsonSpacePacketWitness
/-!
# Rigidity from the single antipodal Gram difference
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}


def delta (W : ℕ → ℕ → ℝ → ℂ) (p q : ℕ) (t : ℝ) :=
  (W p p t).re + (W q q t).re - 2 * (W p q t).re

include u

theorem Represents.delta_eq (p q : ℕ) (b : t ∈ Set.Ioo (0:ℝ) 1) :
    delta W p q t = ‖packet φ p t - packet φ q t‖^2 := by
  have v := u.packet_pair (p:=q) (q:=p) b b
  rw [show (t+t)/2=t by ring] at v
  rw [delta,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),u.packet_square b,u.packet_square b,
    v,RCLike.re_to_complex,Complex.sub_re,Complex.one_re]
  ring

theorem Represents.midpoint_iff (p q : ℕ) :
    delta W p q (1/2) = 0 ↔ state φ p 0 = state φ q 0 := by
  rw [u.delta_eq _ _ (by norm_num),sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]
  simp [packet,position]

theorem Represents.midpoint_equal [CompleteSpace E] {p q : ℕ} (h : state φ p 0 = state φ q 0) :
    Set.EqOn (state φ p) (state φ q) zone := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (u.analytic p) (u.analytic q)
    zone_connected zero_zone
  apply tends_evol.frequently
  apply Eventually.frequently
  filter_upwards with t
  simpa only [u.evolve_state p zero_zone,u.evolve_state q zero_zone,zero_add,evolDate] using
    congrArg (u.evolution t) h

#print axioms Represents.delta_eq
#print axioms Represents.midpoint_iff
#print axioms Represents.midpoint_equal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
