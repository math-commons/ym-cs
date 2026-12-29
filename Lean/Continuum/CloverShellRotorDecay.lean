import CloverShellRotorCoupled
/-! The exact normalized displaced density obeys weighted mixing. This includes any integer determinant level. -/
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

open YMCS.CountableRows YMCS.Ward.Path
variable [LinearOrder (Free l M)] {μ : Measure (Modes l M)}
    {w v : Free l M → ℝ} {K : ℝ}

def Mixing (W : Form (Slice.bare l M τ A V U)) (k : ℤ) (B ε r : ℝ) :=
  ∀ [LinearOrder (Free l M)] {w v : Free l M → ℝ},
    Growth l M r w → (∀ i, 1 ≤ v i * w i) →
    Separates (balls l M (B^ε)) w v (tilt W (√B)⁻¹ (density (l.val*B) k))

lemma display_mix (h : Displays s Z₀ P C F D₀) (u : Tuning s C P)
    (e : amplitude P ≤ 1/10) (a : Growth l M (rateOut s) w) (b : ∀ i, 1 ≤ v i * w i) :
    Separates (balls l M (P.δ/P.t)) w v (tilt Z₀ P.t F) := by
  apply Separates.scale (coupled_product h.bound u a e b) h.regular
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos (P.tp.trans_le P.td) P.tp)] with X x
  rw [tilt_value _ _ h.regular,← h.reads X x (atSource_small s P X x u),
    ← source_exponent s D₀ h.bound u X x]
  simp only [exponent,field,slot,subset_univ,if_true,one_mul]

omit [LinearOrder (Free l M)] in
theorem mixing_expansion (s : Scale l m H) (τ : ℝ) (k : ℤ) (a : 0 < ε) (b : ε < 1/6) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {Z : Form (Slice.bare l M τ Torus.energy V U)} {G : RootIndex l M → HighSeries l M},
      Represents s Z (l.val*B) k (allowed s) G → Mixing Z k B ε (rateOut s) := by
  filter_upwards [tuned s τ k a b,eventually_gt_atTop 0,
    (perturbation_zero b (windowHigh s τ k)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))] with B u p z M U V Z G h inst w v e d
  obtain ⟨P,o,t,j,r,_⟩ := u
  have unit : OutputUnits (l.val*B) l P.t := by rw [OutputUnits,t,units_at l p]
  have x : Separates (balls l M (P.δ/P.t)) w v (tilt Z P.t (density (l.val*B) k)) :=
    display_mix (display s Z h le_rfl unit) o (r.trans_le z.le) e d
  rwa [j,t] at x

end
end YMCS.Torus.Vacuum.Comparison
