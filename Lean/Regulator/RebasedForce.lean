import EquivalentInput
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


variable {u v a : ℝ}

variable {P : Field (fine l M) → ℝ} (B₀ : Branch l M β τ A)
  (eqn : P =ᶠ[𝓝 1] A)
open YMCS.AnalyticHistory
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1)) {G : ScoreRows.Expansion l M}


include old ht eqn in
theorem rebase_nl (repr : ScoreRows.Represents β τ P b G) (p : 0 < b) (s : 0 < σ) (d : σ ≤ 1)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1) (i : Slot l M) :
    evaluate (unitPoint v hv) (nl H σ G i) =
    componentCL i.1 i.2
      ((jointCL l M v).2 - response B₀ (jointCL l M v).1 -
        (σ*b)⁻¹ • inverse H (grad l M β τ P ((σ*b) • jointCL l M v))) := by
  let w := (jointCL l M v).2 - response B₀ (jointCL l M v).1
  let Z := grad l M β τ P ((σ*b) • jointCL l M v)
  let X := H.op w - (σ*b)⁻¹ • Z
  have a (j : Slot l M) : evaluate (unitPoint v hv) (residual σ (G j)) =
      (X j.1 j.2:ℂ) := by
    have f := force_germ (l := l) (β := β) (τ := τ) eqn b j
    have g := (smooth old b j).congr_of_eventuallyEq f
    have z := f.eq_of_nhds.trans (ScoreRows.vanish B₀ old b j)
    rw [AnalyticHistory.residual,map_smul,tail_read (repr j) g z v hv s.le d,
      f.fderiv_eq,force_derivative B₀ old ht H,force,map_smul (jointCL l M)]
    change σ⁻¹ • ((-b⁻¹) • componentCL j.1 j.2 Z -
        (σ*b) • (-b⁻¹) • componentCL j.1 j.2 (H.op w)) =
      componentCL j.1 j.2 (H.op w - (σ*b)⁻¹ • Z)
    rw [map_sub (componentCL j.1 j.2),map_smul (componentCL j.1 j.2),smul_sub,smul_smul,smul_smul,smul_smul,
      show σ⁻¹ * -b⁻¹ = -(σ*b)⁻¹ by field_simp,
      show σ⁻¹ * (σ*b) * -b⁻¹ = -1 by field_simp,neg_smul,neg_one_smul]
    abel
  rw [nl,combine_real H _ _ X a]
  dsimp only [X]
  rw [map_sub (inverse H),ScoreRows.left,map_smul (inverse H)]
  rfl

variable (repr : ScoreRows.Represents β τ P b G) (p : 0 < b) (s : 0 < σ) (d₀ : σ ≤ 1)
    (a₀ : 0 ≤ t) (e : t ≤ 1/2)
    (w : AngleSlot M → ℝ) (hw : ∀ j, |w j| ≤ 1)

include eqn old ht repr p s d₀ a₀ e in
theorem rebase_step (x : Slot l M → ℝ) (hx : ∀ j, |x j| ≤ 1/2) (i : Slot l M) :
    ImplicitRows.next (lin B₀ t) (nl H σ G) (extRows M t) (unitPoint w hw)
      (fun j => x j) i = componentCL i.1 i.2
        (vector x - (σ*b)⁻¹ • inverse H (grad l M β τ P (pair σ b t w x))) := by
  let v := Sum.elim x (t • w)
  have hv : ∀ j, |v j| ≤ 1 := by
    rintro (j|j)
    · exact (hx j).trans (by norm_num)
    change |t * w j| ≤ _
    rw [abs_mul,abs_of_nonneg a₀]
    exact (mul_le_of_le_one_right a₀ (hw j)).trans (by linarith)
  have h :
      Sum.elim (fun j => (x j:ℂ)) (readRows (unitPoint w hw) (extRows M t)) =
      fun j => (v j:ℂ) := by
    funext j
    cases j with
    | inl => rfl
    | inr j =>
      change evaluate _ (letter j _) = (↑(t*w j):ℂ)
      rw [letter_eval,Complex.ofReal_mul,mul_comm]
  rw [ImplicitRows.next,h,lin,line_read]
  change _ + evaluate (unitPoint v hv) (nl H σ G i) = _
  have f : jointCL l M v = (t • assemble M w,vector x) := by
    change (assemble M (t • w),vector x) = _
    rw [map_smul]
  have g : (σ*b) • jointCL l M v = pair σ b t w x := by
    rw [f,pair,Prod.smul_mk,smul_smul]
  rw [rebase_nl B₀ eqn old ht H repr p s d₀ v hv,g,f]
  simp only [map_smul,map_sub]
  abel

end
end YMCS.Torus.Vacuum.Slice.Continuation
