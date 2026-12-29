import SlabSwapConvex

/-!
# Interpolate from one measurement without dividing by a norm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

def Midpoints (f : ℕ → ℝ) (n : ℕ) :=
  ∀ i : ℕ, i+2 ≤ n → 2*f (i+1) ≤ f i + f (i+2)

lemma Midpoints.past {f : ℕ → ℝ} (q : Midpoints f n) (j : ℕ) (h : j < n) :
    f j - f 0 ≤ j * (f (j+1) - f j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have y := q j (by omega)
    have u := mul_le_mul_of_nonneg_left
      (by linarith only [y] : f (j+1) - f j ≤ f (j+2) - f (j+1))
      (Nat.cast_nonneg (α:=ℝ) j)
    push_cast
    linarith only [u,y,ih (by omega)]

lemma Midpoints.chord {f : ℕ → ℝ} (q : Midpoints f n) (j : ℕ) (h : j ≤ n) :
    (n:ℝ)*(f j - f 0) ≤ j * (f n - f 0) := by
  by_cases u : j = 0
  · simp [u]
  suffices ∀ k : ℕ, j ≤ k → k ≤ n → (k:ℝ)*(f j - f 0) ≤ j * (f k - f 0) from this n h le_rfl
  intro k y
  induction k, y using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k e ih =>
    intro g
    have v := ih (by omega)
    have w := mul_le_mul_of_nonneg_left (q.past k g) (Nat.cast_nonneg (α:=ℝ) j)
    have t : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    have a : f j - f 0 ≤ j * (f (k+1) - f k) := by
      apply (mul_le_mul_iff_right₀ t).mp
      rw [mul_left_comm (k:ℝ) (j:ℝ)]
      exact v.trans w
    push_cast
    linarith only [a,v]

theorem interpolate {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j)))
    (t : ∀ᶠ n in atTop, Midpoints (f n) n)
    (b : ∃ B, ∀ᶠ n in atTop, f n n ≤ B) (j : ℕ) : g j ≤ g 0 := by
  obtain ⟨B,v⟩ := b
  have u := ((tendsto_const_nhds (x:=B)).sub (h 0)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have y := u.const_mul (j:ℝ)
  rw [mul_zero] at y
  apply sub_nonpos.mp
  refine le_of_tendsto_of_tendsto ((h j).sub (h 0)) y ?_
  filter_upwards [v,t,eventually_ge_atTop j,eventually_gt_atTop 0] with n a c d e
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < (n:ℝ) by positivity),mul_comm]
  exact (c.chord j d).trans (mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity))

theorem weighted_midpoints (l : ℕ) (μ : ℝ) (p : Upper P) :
    ∀ᶠ n in atTop, Midpoints (weightedJump l P μ n) n := by
  obtain ⟨b,h⟩ := fits_exists p
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)]
    with n v
  intro i e
  have u : (i:ℝ)+2 ≤ n := by exact_mod_cast e
  have a (t : ℝ) (x : 0 ≤ t) (y : t ≤ i+2+1) : Fits (move P t) (halfLength n) :=
    h.later x (by unfold halfLength;linarith)
  unfold weightedJump timeWeight
  push_cast
  exact midpoint_weight l μ (a i (by positivity) (by linarith))
    (a _ (by positivity) (by linarith)) (a _ (by positivity) (by linarith))
    (a _ (by positivity) le_rfl)

#print axioms Midpoints.past
#print axioms Midpoints.chord
#print axioms interpolate
#print axioms weighted_midpoints

end YMCS.Marked.InfiniteBox
