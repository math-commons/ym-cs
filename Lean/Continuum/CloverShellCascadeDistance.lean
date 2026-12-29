import CloverShellCascadeForward
/-! The clover path metric controls the quotient coordinate distance including across seams. -/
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

open YMCS.Marked YMCS.Marked.Stencil YMCS.Marked.Shell
variable {N : Shape}

open YMCS.Marked.Replicas

lemma path_near (x y : Site N) (e : ∀ i, dist (locate x) (locate y) ≤ δ * (N i).val) :
    Near δ x y := by
  intro i
  let a := (y i - x i).valMinAbs
  have h : ((((x i).val:ℤ) + a : ℤ) : ZMod (N i).val) =
      (((y i).val:ℤ) : ZMod (N i).val) := by
    simp only [a,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.coe_valMinAbs]
    abel
  obtain ⟨k,b⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have z : ((y i).val:ℝ) - ((x i).val + (a:ℝ)) = (N i).val * (k:ℝ) := by
    exact_mod_cast b
  have p : 0 < ((N i).val:ℝ) := by exact_mod_cast (N i).property
  refine ⟨k,?_⟩
  have f : posn y i - posn x i - k = (a:ℝ)/(N i).val := by
    unfold posn
    field_simp
    linarith
  rw [f,abs_div,abs_of_pos p]
  apply (div_le_iff₀ p).mpr
  refine le_trans ?_ (e i)
  rw [dist_comm]
  change _ ≤ |(1:ℝ)| * YMCS.Ward.Path.length y x
  rw [abs_one,one_mul,YMCS.Ward.Path.length,show |(a:ℝ)| = (a.natAbs:ℝ) by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
  exact single_le_sum (f := fun j => ((YMCS.Ward.Path.offset x y j).natAbs:ℝ))
    (fun _ _ => by positivity) (mem_univ i)

end
end YMCS.Torus.Vacuum.Comparison
