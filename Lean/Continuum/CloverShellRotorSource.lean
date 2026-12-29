import CloverShellRotorLaw
/-! Keep the decay of the displacement alphabet and the interaction at one common rate in fine lattice units. -/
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

structure SourceControl (k : ℤ) (B ε c K r : ℝ) : Prop where
  center : CenteredControl W k B ε c K
  rate : 0 < r
  mixing : Mixing W k B ε (r*l.val)
  input : WilsonFree.Fits (markAt l M) rate.le
    (highInput W ((√B)⁻¹*(2*B^ε))) (sizeAt K ε B)

lemma source_input (s : Scale l m H) (a : 0 < B)
    (Z : Form (Slice.bare l M τ (normalizedAction (l.val*B) (wilsonAction l M B)) V U))
    (d : Controls m H Z) :
    WilsonFree.Fits (markAt l M) (half_pos s.disk.data.pos).le
      (highInput Z ((√B)⁻¹*(2*B^ε))) (sizeAt (Slice.gain l m H s.α) ε B) :=
  high_fits Z s.decay d (initial_range (by positivity : 0 < (l.val:ℝ)*B) Z)
    (half_pos s.disk.data.pos).le (by positivity) ((half_le_self s.disk.data.pos.le).trans s.rate)

variable {g : 0 < ρ} {u : Sequence l τ g.le m t}

def SourceAt (g : 0 < ρ) (u : Sequence l τ g.le m t) (k : ℤ)
    (K r ε q c δ B : ℝ) :=
  ∀ {M : Shape} {n : ℕ} {B₁ E : Branch l M (l.val*B) τ (wilsonAction l M B)}
      {V : Field M}, 0 < n → Tall n M → δ*B ≤ n →
    Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E →
    Small q V → flat (radius B) V →
    ∀ Z : Form (Slice.bare l M τ
      (normalizedAction (l.val*B) (wilsonAction l M B)) V (E.center V)),
      SourceControl Z k B ε c K r

end
end YMCS.Torus.Vacuum.Comparison
