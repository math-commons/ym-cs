import WilsonSpaceTailSupport
/-!
# Spatial smearing separates tightness and loss of power
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} 
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {P : ∀ i, Plane.Base (N i) → ℂ} (v : BoundedPower P)


structure View (N : ℕ → Shape) (P : ∀ i, Plane.Base (N i) → ℂ) (H : Area → ℝ) : Prop where
  bound : BoundedPower P
  refines : RefinesSpace N
  cont : Continuous H
  measured : ∀ f : Bump, Tendsto (fun i => f.error (P i) 0) atTop (𝓝 (f.cost H))
  moves : ∀ f : Bump, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (0:Area),
    ∀ᶠ i in atTop, ∀ v : Plane.Base (N i), chart _ v ∈ V →
      f.error (P i) v ≤ f.error (P i) 0 + ε

namespace View

variable {H : Area → ℝ} (a : View N P H)

include a

theorem zero_of_quiet (h : Quiet N P) (n : 0 ≤ H 0) : H 0 = 0 := by
  by_contra d
  have g := lt_of_le_of_ne n (Ne.symm d)
  obtain ⟨V,v,c⟩ := h (H 0/4) (by linarith)
  obtain ⟨f,p,s,z⟩ := Bump.cost_high a.cont (half_lt_self g) v
  have l := le_of_tendsto_of_tendsto (a.measured f) ((f.mass_limit a.refines).mul_const (H 0/4))
    (c.mono fun i u => f.error_small u z)
  exact (mul_lt_mul_of_pos_left (show H 0/4 < H 0/2 by linarith) p).not_ge (s.trans l)

theorem quiet_of_zero (h : H 0 = 0) : Quiet N P := by
  intro ε e
  obtain ⟨f,p,s⟩ := Bump.cost_low a.cont (show H 0 < ε/32 by rw [h]; positivity)
  have d : 0 < f.mass * (ε/32) := by positivity
  have l := (a.measured f).eventually (gt_mem_nhds
    (show f.cost H < 2*(f.mass*(ε/32)) by linarith only [d,s]))
  have o := (f.mass_limit a.refines).eventually (lt_mem_nhds (half_lt_self p))
  obtain ⟨V,v,c⟩ := a.moves f _ d
  refine ⟨V,v,?_⟩
  filter_upwards [a.bound.pos,l,o,c] with i b t u j
  intro y x
  have q := f.error_control b y
  apply le_of_mul_le_mul_left _ (lt_trans (half_pos p) u)
  have m := mul_lt_mul_of_pos_right u e
  linarith only [m,j y x,t,q,d]

theorem tight_iff (n : 0 ≤ H 0) : spatialTight N P ↔ H 0 = 0 :=
  (quiet_iff a.bound).symm.trans ⟨fun h => a.zero_of_quiet h n,a.quiet_of_zero⟩

#print axioms zero_of_quiet
#print axioms quiet_of_zero
#print axioms tight_iff

end View
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
