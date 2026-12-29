import ShortScan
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

/-- Any positive seed volume suffices. Only the *time* length is
shortened at each step, even when the other periods are very long. -/
theorem Below.all [G.NeBot] (z : Below l D w G V) (v : 0 < V)
    (hl : 9 ≤ l.val) (g : ∀ᶠ i in G, Vertical (w i)) (d : Tendsto D G atTop)
    (h : ℕ) (M : Shape) :
    Settles G (traceAt l D w h M) := by
  let r := (l.val-1)/8
  have q : 0 < r := by unfold r; omega
  have a : 8*r < l.val := by unfold r; omega
  have b : ∀ n : ℕ, Below l D w G ((rate l r)^n * V) := by
    intro n
    induction n with
    | zero => simpa using z
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact ih.larger q a g d
  have t := ((tendsto_pow_atTop_atTop_of_one_lt
    (rate_gt q (by omega : r < l.val))).atTop_mul_const v).atTop_mul_const
      (by positivity : 0 < ((l.val:ℝ)^h)^3)
  obtain ⟨n,e⟩ := (t.eventually (eventually_gt_atTop (count M))).exists
  exact b n h M e

def adjusted (β : ι → ℝ) (K : ℤ) (c : ι → ℝ) := fun i => normalized (β i) K (c i)

theorem wilson_all [G.NeBot] (z : Below l D (adjusted β K c) G V) (v : 0 < V)
    (hl : 9 ≤ l.val) (p : ∀ᶠ i in G, 0 ≤ β i) (d : Tendsto D G atTop)
    (h : ℕ) (M : Shape) :
    Settles G (traceAt l D (adjusted β K c) h M) :=
  z.all v hl (p.mono (fun i g => wilson g K (c i))) d h M

end
end YMCS.Torus.ShortTrace
