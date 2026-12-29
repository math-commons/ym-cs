import SignedFiveSieve
/-! The polynomial part of the bad-face union is invisible at every algebraic order. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def correction (d : ℕ) (x : ℝ) := 1-sieve d x

lemma correction_succ (d : ℕ) :
    correction (d+1) = fun x => correction d x -
      (-((d:ℝ)+1)⁻¹) * (x^1 * sieve d x) := by
  funext x
  unfold correction
  rw [sieve]
  ring

lemma correction_int (d : ℕ) : Readable (correction d) := by
  induction d with
  | zero =>
    intro M T h t
    simp [correction,sieve]
  | succ d h =>
    rw [correction_succ]
    exact h.reduce (sieve_int d 1) _

lemma zero_rapid (l : ℕ+) (τ : ℝ) (k : ℤ) (L : Period) (n : ℕ) :
    Rapid l τ k L n (fun _ => 0) := by
  refine ⟨1,zero_lt_one,fun j => Eventually.of_forall fun q M _ d a z _ => ?_⟩
  simp only [tallyAt,tally,zero_smul,integral_zero,zero_div,norm_zero,one_mul]
  exact (pow_pos q.pos _).le

theorem finite_corrections (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (n d : ℕ) :
    Rapid l τ k L n (correction d) := by
  induction d with
  | zero =>
    have e : correction 0 = fun _ => 0 := by funext x; simp [correction,sieve]
    rw [e]
    exact zero_rapid _ _ _ _ _
  | succ d ih =>
    rw [correction_succ]
    exact ih.reduce (sieve_moment k h l p n d (by decide : 0 < 1)) p (correction_int d)
      (sieve_int d 1) _

end YMCS.Marked.Shell.LocalPhase
end
