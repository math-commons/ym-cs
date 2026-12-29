import CloverShellCascadeSum
/-! Estimate on the outgoing core with any bounded incoming subtraction. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

variable (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label) (z : I → ℂ)

def spreadPrice (l : ℕ+) (K H ε : ℝ) (B : ℝ) :=
  (2*factor l K 1 + H)*(B^ε)^2

def highFee (l : ℕ+) (n : ℕ) (K H ε r L B : ℝ) :=
  (2*spreadPrice l K H ε B)^n * Real.exp (r*6) * Real.exp (-(r*L))

lemma spread_le (h : 0 ≤ H) (l : ℕ+) (K ε B : ℝ) :
    2*(factor l K 1*(B^ε)^2) ≤ spreadPrice l K H ε B := by
  rw [spreadPrice,add_mul,mul_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma shift_le (h : Located D τ B ε k c K r) (f : flat (radius B) V)
    (e : 0 ≤ ε) (u : 1 ≤ B) (i : I) (w : ‖z i‖ ≤ H) :
    ‖shifts x a z D τ B k V i‖ ≤ spreadPrice l K H ε B := by
  obtain ⟨g,U,Z,t,q⟩ := h V f
  rw [shifts,t.mean,spreadPrice,add_mul,mul_assoc]
  have u₀ := Real.one_le_rpow u e
  refine (norm_sub_le _ _).trans (add_le_add ((q.center.mean _ _).1.trans ?_) (w.trans ?_))
  · have j : 0 ≤ factor l K 1 * (B^ε)^2 := by unfold factor; positivity
    exact le_mul_of_one_le_left j (by norm_num)
  · exact le_mul_of_one_le_right ((norm_nonneg _).trans w) (one_le_pow₀ u₀)

theorem high_bound (h : Located D τ B ε k c K r) (g : 0 < K) (f : flat (radius B) V)
    (p : 0 ≤ B/τ) (e : 0 ≤ ε) (u : 1 ≤ B) (b : 0 ≤ H) (w : ∀ i ∈ S, ‖z i‖ ≤ H)
    {L : ℝ} (s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L ≤ dist (locate (x i)) (locate (x j))) :
    ‖remainderWord S x a z D τ B k V‖ ≤ highFee l S.card K H ε r L B :=
  remainder_bound S x a z h g f p (spread_le b l K ε B)
    (fun i t => shift_le x a z h f e u i (w i t)) s

end
end YMCS.Torus.Vacuum.Comparison
