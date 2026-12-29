import FiniteLevel

/-!
# Isotropic five-box targets at a fixed mesh

Only log traces on positive integer multiples of the common length are read.
The continuum and blocked-integral estimates are external to this algebra.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

abbrev Shape3 := ℕ × ℕ × ℕ
abbrev Logs := Shape3 → ℝ

def vol (s : Shape3) : ℝ := (s.1 : ℝ) * s.2.1 * s.2.2
def little : Shape3 := (1,1,1)
def big : Shape3 := (2,2,2)
def triple : Shape3 := (1,1,3)
def sheet : Shape3 := (1,3,3)
def cube : Shape3 := (3,3,3)
def Targets (s : Shape3) : Prop := s = triple ∨ s = sheet ∨ s = cube
def Boxes (s : Shape3) : Prop := s = little ∨ s = big ∨ Targets s

def bulk (F : Logs) := (F big - F little)/7
def offset (F : Logs) := F little - bulk F
def errorAt (F : Logs) (s : Shape3) := F s - bulk F * vol s - offset F

/-- The cell comparison in terminal-cells.md, with products taken componentwise. -/
def cellDiff (F : Logs) (h s : Shape3) :=
  F (h*s) - vol s * F h - (F s - vol s * F little)

def adjust (F : Logs) (u v : ℝ) : Logs := fun s => F s + u * vol s + v

lemma vol_mul (h s : Shape3) : vol (h*s) = vol h * vol s := by
  simp [vol]
  ring

lemma cell_adjust (F : Logs) (h s : Shape3) (u v : ℝ) :
    cellDiff (adjust F u v) h s = cellDiff F h s := by
  have a : vol little = 1 := by norm_num [vol,little]
  rw [cellDiff,cellDiff]
  simp only [adjust,vol_mul,a]
  ring

lemma offset_adjust (F : Logs) (u v : ℝ) :
    offset (adjust F u v) = offset F + v := by
  norm_num [offset,bulk,adjust,vol,big,little]
  ring

lemma cell_cancel (F : Logs) (s : Shape3) :
    cellDiff F big s - cellDiff F s big = 7 * errorAt F s := by
  have v : vol big = 8 := by norm_num [vol,big]
  rw [cellDiff,cellDiff,mul_comm big s,v]
  unfold errorAt offset bulk
  ring

theorem residual_rows (F : Logs) :
    7 * errorAt F triple = 7 * F triple - 2 * F big - 5 * F little ∧
    7 * errorAt F sheet = 7 * F sheet - 8 * F big + F little ∧
    7 * errorAt F cube = 7 * F cube - 26 * F big + 19 * F little := by
  norm_num [errorAt,bulk,offset,vol,triple,sheet,cube]
  constructor
  · ring
  constructor <;> ring

variable {F : Logs} {ε L : ℝ} {k r : ℕ}

def tolerance (r : ℕ) : ℝ := 1 / (2^120 * ((r:ℝ)+1)^9)
lemma tol_pos (r : ℕ) : 0 < tolerance r := by unfold tolerance; positivity

/-- Five inequalities, up to the permutations supplied by the ordinary trace. -/
structure Fit (F : Logs) (r : ℕ) : Prop where
  count : exp (offset F) ≤ (r:ℝ)+1/8
  residual : ∀ s, Boxes s → |errorAt F s| ≤ tolerance r

theorem of_cells (w : exp (offset F) ≤ (r:ℝ)+1/8)
    (a : ∀ s, Targets s → |cellDiff F big s - cellDiff F s big| ≤ 7*tolerance r) :
    Fit F r := by
  refine ⟨w,?_⟩
  intro s b
  rcases b with rfl | rfl | h
  · simpa [errorAt,offset,vol,little] using (tol_pos r).le
  · have z : errorAt F big = 0 := by
      norm_num [errorAt,offset,bulk,vol,big]; ring
    rw [z,abs_zero]
    exact (tol_pos r).le
  · have j := a s h
    rw [cell_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)] at j
    linarith only [j]

theorem two_sided (w : exp (offset F) ≤ (r:ℝ)+1/8)
    (a : ∀ s, Targets s → |cellDiff F big s| ≤ L ∧ |cellDiff F s big| ≤ L)
    (b : 2*L ≤ 7*tolerance r) : Fit F r := by
  refine of_cells w fun s h => (abs_sub _ _).trans ((add_le_add (a s h).1 (a s h).2).trans ?_)
  linarith only [b]


/-- Explicit absorption of the analytic loss. A constant independent of the
level and of the number of prior blockings suffices. -/
theorem budget (hk : 0 < k) (hL : 0 ≤ L)
    (margin : 2 * L * (2^120 * 3^9) ≤ 7 * (k:ℝ)^3) :
    2 * (L / (k:ℝ)^12) ≤ 7 * tolerance (2*k) := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h' : 0 < (k:ℝ) := zero_lt_one.trans_le h
  have y := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(k:ℝ)+1)
    (show 2*(k:ℝ)+1 ≤ 3*k by linarith only [h]) 9
  unfold tolerance
  push_cast
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2 * L * (2^120 * (3*(k:ℝ))^9) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by positivity)) (by positivity)
    _ = 2 * L * (2^120 * 3^9) * (k:ℝ)^9 := by ring
    _ ≤ 7 * (k:ℝ)^3 * (k:ℝ)^9 := mul_le_mul_of_nonneg_right margin (by positivity)
    _ = _ := by ring

theorem eventual_budget (hL : 0 ≤ L) :
    ∀ᶠ k : ℕ in atTop, 2 * (L / (k:ℝ)^12) ≤ 7 * tolerance (2*k) := by
  have f : Tendsto (fun k : ℕ => (k:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, f.eventually
    (eventually_ge_atTop (2 * L * (2^120 * 3^9) / 7))] with k h i
  apply budget h hL
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<7)).mp i

/-- The exact finite-level comparison need only hold along a joint fine family.
The point at which this occurs may depend arbitrarily on k. -/
def CellBound (F : Logs) (k : ℕ) (L : ℝ) : Prop :=
  exp (offset F) ≤ 2*(k:ℝ) ∧ ∀ s, Targets s →
    |cellDiff F big s| ≤ L / (k:ℝ)^12 ∧ |cellDiff F s big| ≤ L / (k:ℝ)^12

theorem eventual_fit (hL : 0 ≤ L) :
    ∀ᶠ k : ℕ in atTop, ∀ F : Logs, CellBound F k L → Fit F (2*k) := by
  filter_upwards [eventual_budget hL] with k h
  intro F a
  apply two_sided _ a.2 h
  push_cast
  exact a.1.trans (le_add_of_nonneg_right (by norm_num))

#print axioms budget
#print axioms eventual_budget
#print axioms eventual_fit

#print axioms cell_adjust
#print axioms offset_adjust
#print axioms cell_cancel
#print axioms residual_rows
#print axioms of_cells
#print axioms two_sided

end FiveBox
end YMCS.Marked.FiniteLevel
