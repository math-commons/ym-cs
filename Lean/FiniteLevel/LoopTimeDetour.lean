import LoopTimeReplace
/-!
# Physical stability under reroutings for arbitrary times and spectator layers
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open MomentCap
variable {β d : ℝ} {k : ℤ} {m : ℕ} {i : Axis}
variable {A B : Layer N i}

open Average
variable {I : Type} {f : Filter I} {W : I → Shape} {b : I → ℝ}
variable {A B : ∀ j, Spatial (W j)} {r : I → ℕ}

def SmallCost (b : I → ℝ) (f : Filter I) (r : I → ℕ) :=
  Tendsto (fun j => (r j:ℝ)^2 * (Real.log (b j)/b j)) f (𝓝 0)

lemma price_limit (m : ℕ) (h : SmallCost b f r) :
    Tendsto (fun j => (r j:ℝ) * Real.sqrt (4 * radiusAt m (b j))) f (𝓝 0) := by
  unfold SmallCost at h
  have e := (h.mul_const (4 * (200 + 8*(m:ℝ)))).sqrt
  rw [zero_mul,Real.sqrt_zero] at e
  refine e.congr fun j => ?_
  rw [show (r j:ℝ)^2 * (Real.log (b j)/b j) * (4*(200+8*(m:ℝ))) =
      (r j:ℝ)^2 * (4 * radiusAt m (b j)) by unfold radiusAt; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]

theorem detour (c : Tendsto b f atTop)
    (u : ∀ᶠ j in f, Layer.Control (W j) (b j) k m m)
    (edit : ∀ᶠ j in f, Between (A j) (B j) (r j)) (few : SmallCost b f r)
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j =>
      expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (insertion (B j) (t j)::L j))) f (𝓝 0) := by
  refine replacement c u _ _ _ (fun _ => rfl) (price_limit m few) ?_
  filter_upwards [edit,u] with j a h U z
  exact between_bound (radius_pos m h.beta) z _ a

lemma disappear (c : Tendsto b f atTop)
    (u : ∀ᶠ j in f, Layer.Control (W j) (b j) k m m)
    (few : SmallCost b f r) (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2))
    (p : ∀ᶠ j in f, ∀ U : Field (W j), admitted (radiusAt m (b j)) U ≠ 0 →
      ‖(insertion (A j) (t j)).fn U - 1‖ ≤ (r j:ℝ) * Real.sqrt (4 * radiusAt m (b j))) :
    Tendsto (fun j => expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  let D := fun j => insertion (A j) (t j)
  have y := replacement c u D (fun j => neutral (D j)) L (fun _ => rfl) (price_limit m few) p
  exact y.congr fun j => by simp [neutral,D,funext (Layer.cons _ _)]

theorem rectangle_motion (c : Tendsto b f atTop)
    (u : ∀ᶠ j in f, Layer.Control (W j) (b j) k m m)
    (x : ∀ j, Plane.Base (W j)) (a d : I → ℕ)
    (few : SmallCost b f (fun j => a j * d j))
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j =>
      expectation (b j) k (Layer.eval (insertion (Spatial.box (x j) (a j) (d j)) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  refine disappear (A:=fun j => Spatial.box (x j) (a j) (d j)) c u few t L ?_
  filter_upwards [u] with j h U z
  exact rectangle_bound (radius_pos m h.beta) z _ _ _ _

theorem balanced_motion (c : Tendsto b f atTop)
    (u : ∀ᶠ j in f, Layer.Control (W j) (b j) k m m)
    (a : ∀ᶠ j in f, (A j).balanced)
    (few : SmallCost b f (fun j => (A j).word.length^2))
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j => expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  refine disappear (A:=A) c u few t L ?_
  filter_upwards [u,a] with j h q U z
  exact balanced_bound (radius_pos m h.beta) z _ q

#print axioms price_limit
#print axioms detour
#print axioms disappear
#print axioms rectangle_motion
#print axioms balanced_motion

end YMCS.Torus.WilsonLoop.Time
