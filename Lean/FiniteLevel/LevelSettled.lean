import LevelTrail
/-!
# All fixed observation grids on the same physical sequence
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}


variable {ρ : ℝ}

/-- The retained family at a fixed fine grid must have one coherent shape
as a function of the number of finer steps. -/
def Stops (B : Schedule) (l : ℕ+) (k : ℕ) (s : Shape3) (ρ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∃ J : ℕ → Laws (site B s j), Thermal.Coherent J ∧
    ∀ᶠ n in atTop, AtStop B l k s j n (J n) ρ

theorem Stops.full (h : Stops B l k s ρ) (i : 2 ≤ k) (p : 32 ≤ B.ell) (e : B.ell = l.val)
    (j : ℕ) (v : 0 < ρ) :
    Thermal.Stops l 1 k (site B s j) (betaAt B j) := by
  refine Thermal.sufficient (x:=fun u => (l.val:ℝ)^u * ((l.val:ℝ)^j*(3*ρ))) ?_ ?_
  · have z : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
    exact (tendsto_pow_atTop_atTop_of_one_lt z).atTop_mul_const (by positivity)
  have r : Tendsto (fun n : ℕ => n+j) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  filter_upwards [r.eventually h] with n t
  rw [site_grid e,beta_grid e]
  obtain ⟨J,c,b⟩ := t
  refine ⟨J,c,?_⟩
  filter_upwards [b,eventually_gt_atTop 0] with u a w
  simpa only [exactLaw,pow_add,mul_assoc] using a.paid i p e w

theorem Stops.law (h : Stops B l k s ρ) (i : 2 ≤ k) (p : 32 ≤ B.ell) (e : B.ell = l.val)
    (j : ℕ) (v : 0 < ρ) :
    Tendsto (fun n => observedDensity l 1 k n (betaAt B j) (site B s j))
      atTop (𝓝 (observedLimit l 1 k (site B s j) (betaAt B j))) :=
  (h.full i p e j v).converges

open MeasureTheory

theorem Stops.probes (h : Stops B l k s ρ) (i : 2 ≤ k) (p : 32 ≤ B.ell) (e : B.ell = l.val)
    (j : ℕ) (v : 0 < ρ) {f : Field (site B s j) → ℂ} (mf : Measurable f)
    {C : ℝ} (b : ∀ U, ‖f U‖ ≤ C) :
    Tendsto (fun n => (exactLaw l B s k j n).normalizedProbe f) atTop
      (𝓝 (∫ U, f U * observedLimit l 1 k (site B s j) (betaAt B j) U ∂prior (site B s j))) :=
  (h.full i p e j v).probes mf b

#print axioms Stops.full
#print axioms Stops.law
#print axioms Stops.probes

end YMCS.Level
