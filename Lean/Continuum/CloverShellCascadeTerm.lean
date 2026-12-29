import CloverShellCascadeRest
/-! Every nonempty term gains the same separation exponent, independently of its cardinality. -/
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

variable {R L : ℝ}

theorem term_bound (h : Located D τ B ε k c K r) (g : 0 < K) (f : flat (radius B) V)
    (j : 2*(factor l K 1*(B^ε)^2) ≤ R)
    (d : ∀ i ∈ S, ‖shifts x a z D τ B k V i‖ ≤ R)
    (s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L ≤ dist (locate (x i)) (locate (x j)))
    (T : Finset I) (o : T ∈ S.powerset.erase ∅) :
    ‖momentAt D τ B k V T x a * ∏ i ∈ S \ T, shifts x a z D τ B k V i‖ ≤
      R^S.card * Real.exp (r*6) * Real.exp (-(r*L)) := by
  have v : T ⊆ S := mem_powerset.mp (mem_erase.mp o).2
  have q := moment_cluster h g f T x a (nonempty_iff_ne_empty.mpr (mem_erase.mp o).1)
    (L := L) (fun i u j w => s i (v u) j (v w))
  have t : 0 ≤ 2*(factor l K 1*(B^ε)^2) := by unfold factor; positivity
  have e := t.trans j
  have b := Finset.prod_le_prod (s := S \ T) (f := fun i => ‖shifts x a z D τ B k V i‖)
    (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun i w => d i (mem_sdiff.mp w).1)
  rw [prod_const] at b
  rw [norm_mul,norm_prod]
  refine (mul_le_mul q b (by positivity) (by positivity)).trans ?_
  calc
    _ ≤ (R^T.card * Real.exp (r*6) * Real.exp (-(r*L))) * R^(S \ T).card := by gcongr
    _ = _ := by rw [← show (S \ T).card + T.card = S.card by rw [card_sdiff_of_subset v,Nat.sub_add_cancel (card_le_card v)],pow_add]; ring

end
end YMCS.Torus.Vacuum.Comparison
