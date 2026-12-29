import WilsonSpaceTorusLimits
/-!
# Stability under discrete approximants in spatial total variation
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

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)


def Tracks (N : ℕ → Shape) (V : ∀ i, Plane.Base (N i) → ℂ) (f : Window) :=
  (∀ᶠ i in atTop, ∑ x, ‖V i x‖ ≤ 1) ∧
    Tendsto (fun i => ∑ x, ‖V i x - sample (N i) f x‖) atTop (𝓝 0)

theorem Tracks.exact {f : Window} {v : ℕ → Window} (u : Tendsto v atTop (𝓝 f)) :
    Tracks N (fun i => sample (N i) (v i)) f := by
  refine ⟨Eventually.of_forall fun _ => sample_mass _ _,?_⟩
  have b := u.dist (tendsto_const_nhds (x:=f))
  rw [dist_self] at b
  exact squeeze_zero (fun _ => sum_nonneg (fun _ _ => norm_nonneg _))
    (fun _ => sample_lip _ _ _) b

include u

theorem TorusLimit.moving (p q : ℕ) {f g : Window}
    (c : Tracks N (fun i => F i p) f) (e : Tracks N (fun i => F i q) g)
    (w : t ∈ Set.Ioo (0:ℝ) 1) (a : Near (span N) atTop x t) :
    Tendsto (fun i => ink N b k L F p q i (x i)) atTop (𝓝 (R p q f g t)) := by
  have b₀ := (c.2.add e.2).mul_const (modulus θ (pad t)+1)
  rw [add_zero,zero_mul] at b₀
  have h : Tendsto (fun i => ink N b k L F p q i (x i) - tested N b k L p q f g i (x i))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b₀
    filter_upwards [u.tests.amount p q a w,e.1] with i d j
    rw [ink,tested,add_sub_add_left_eq_sub,add_mul]
    exact stencil_perturb d ((norm_nonneg _).trans (d 0 0)) j (sample_mass _ _)
  simpa only [zero_add,sub_add_cancel] using h.add (u.limit p q f g _ w _ a)

#print axioms Tracks
#print axioms Tracks.exact
#print axioms TorusLimit.moving
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
