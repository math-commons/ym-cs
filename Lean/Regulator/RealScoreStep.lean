import ForceRemainder
import RealImplicit

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1))

variable {b : ℝ} {G : Expansion l M}

variable (repr : Represents β τ A b G) (p : 0 < b) (s : 0 < σ) (d : σ ≤ 1)
    (a : 0 ≤ t) (e : t ≤ 1/2)
    (u : AngleSlot M → ℝ) (hu : ∀ j, |u j| ≤ 1)


def vector (x : Slot l M → ℝ) : Space2 l M :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun k => x (j,k)

def pair (σ b t : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  ((σ*b*t) • assemble M u, (σ*b) • vector x)

include old ht repr p s d a e
theorem value_step (x : Slot l M → ℝ) (hx : ∀ j, |x j| ≤ 1/2) (i : Slot l M) :
    ImplicitRows.next (lin B t) (nl H σ G) (extRows M t) (unitPoint u hu)
      (fun j => x j) i = componentCL i.1 i.2
        (vector x - (σ*b)⁻¹ • inverse H (grad l M β τ A (pair σ b t u x))) := by
  let v := Sum.elim x (t • u)
  have hv : ∀ j, |v j| ≤ 1 := by
    rintro (j|j)
    · exact (hx j).trans (by norm_num)
    change |t * u j| ≤ _
    rw [abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_right a (hu j)).trans (by linarith)
  have h :
      Sum.elim (fun j => (x j:ℂ)) (readRows (unitPoint u hu) (extRows M t)) =
      fun j => (v j:ℂ) := by
    funext j
    cases j with
    | inl => rfl
    | inr j =>
      change evaluate _ (letter j _) = (↑(t*u j):ℂ)
      rw [letter_eval,Complex.ofReal_mul,mul_comm]
  rw [ImplicitRows.next,h,lin,line_read]
  change _ + evaluate (unitPoint v hv) (nl H σ G i) = _
  have f : jointCL l M v = (t • assemble M u,vector x) := by
    change (assemble M (t • u),vector x) = _
    rw [map_smul]
  have g : (σ*b) • jointCL l M v = pair σ b t u x := by
    rw [f,pair,Prod.smul_mk,smul_smul]
  rw [evaluate_nl B old ht H repr p s d v hv,g,f]
  simp only [map_smul,map_sub]
  abel


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
