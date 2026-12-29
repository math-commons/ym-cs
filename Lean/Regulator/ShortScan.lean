import ShortVolume
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

open Bridge.Chart
open Vacuum.Forest (count)
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial ( input_count input_size)
variable {l : ℕ+} {B V : ℝ} {β c : ι → ℝ} {K : ℤ}
  {M : Shape} {D : ι → ℕ} {h : ℕ} {w : ι → Shape → ℝ}

def anchorAt (l : ℕ+) (D : ι → ℕ) (w : ι → Shape → ℝ) (h : ℕ) (M : Shape) :=
  fun i => w i (box M (l.val^(D i-(h+1))) (l.val^(D i-h)))

theorem band {r : ℕ} (a : 8*r < l.val) (g : ∀ᶠ i in G, Vertical (w i))
    (d : Tendsto D G atTop) (z : Below l D w G V)
    (x : count M < rate l r * V * ((l.val:ℝ)^h)^3) (j : ℕ) :
    Band l.val r (l.val^j) G (scan l D w h M j) (anchorAt l D w h M) (traceAt l D w h M) := by
  have later : ∀ᶠ i in G, h+(j+1) ≤ D i := d.eventually (eventually_ge_atTop _)
  refine ⟨?_,?_,?_,?_⟩
  · exact g.mono (fun i b => panel b M (by positivity))
  · intro t p b
    refine (z _ _ (fits (by omega : r < l.val) x p b)).change ?_
    filter_upwards [later] with i l₀
    rw [traceAt,box_scale M l _ p (by positivity),← pow_add,
      show D i-(h+(j+1))+(j+1) = D i-h by omega]
    rfl
  · filter_upwards [later] with i l₀
    rw [scan,← pow_add,show D i-(h+(j+1))+j = D i-(h+1) by omega]
    rfl
  filter_upwards [later] with i l₀
  rw [scan,← pow_succ',← pow_add,show D i-(h+(j+1))+(j+1) = D i-h by omega,
    box_same]
  rfl

theorem Below.larger [G.NeBot] {r : ℕ} (z : Below l D w G V)
    (q : 0 < r) (a : 8*r < l.val) (g : ∀ᶠ i in G, Vertical (w i))
    (d : Tendsto D G atTop) :
    Below l D w G (rate l r * V) := by
  intro h M x
  exact extend q a (band a g d z x)

end
end YMCS.Torus.ShortTrace
