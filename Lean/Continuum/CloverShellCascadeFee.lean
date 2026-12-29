import CloverShellCascadeInstall
/-! The numerical fee at the physical normalization tends to zero with any polynomial variation loss. -/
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

open YMCS.Marked.Replicas YMCS.Marked.Shell.Unpaired
open Slice.Continuation.Combined.Axial.RegularCover
variable {q : Mesh 1} {X : Samples n} {L θ : ℝ}

def stepFee (l : ℕ+) (n : ℕ) (K H ε r δ : ℝ) (q : Mesh 1) :=
  highFee l n K H ε r (δ*cooling l q) (cooling l q) / (q.a^3)^n

lemma fee_nonneg (l : ℕ+) (n : ℕ) (K ε r δ : ℝ) (q : Mesh 1) (w : 0 ≤ H) :
    0 ≤ stepFee l n K H ε r δ q := by
  have u := q.pos
  exact div_nonneg (highFee_nonneg _ _ _ _ _ _ _ w) (by positivity)

lemma mesh_scale (l : ℕ+) (n : ℕ) (q : Mesh 1) :
    ((q.a^3)^n)⁻¹ = (l.val / 4 : ℝ)^(3*n) * cooling l q ^ (3*n) := by
  have p := q.pos
  rw [← pow_mul,← inv_pow,← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div,cooling_eq,beta]
  field_simp

lemma mesh_fee {P : Period} (l : ℕ+) (n : ℕ) (K H ε p : ℝ) (a : 0 < r) (b : 0 < δ) :
    Tendsto (fun q => cooling l q ^ p * stepFee l n K H ε r δ q)
      (approach thermalNode P) (𝓝 0) := by
  have t := ((fee_zero l K H ε (p + ↑(3*n)) n a b).comp (cool_limit (L := P) l)).const_mul
    ((l.val / 4 : ℝ)^(3*n))
  rw [mul_zero] at t
  refine t.congr fun q => ?_
  have h : 0 < cooling l q := div_pos (beta_pos q) (by positivity)
  simp only [Function.comp_apply,stepFee,Real.rpow_add h,Real.rpow_natCast]
  rw [div_eq_mul_inv _ ((q.a^3)^n),mesh_scale]
  ring

lemma mesh_fee_zero {P : Period} (l : ℕ+) (n : ℕ) (K H ε : ℝ) (a : 0 < r) (b : 0 < δ) :
    Tendsto (stepFee l n K H ε r δ) (approach thermalNode P) (𝓝 0) := by
  simpa only [Real.rpow_zero,one_mul] using (mesh_fee (P := P) l n K H ε 0 a b)

end
end YMCS.Torus.Vacuum.Comparison
