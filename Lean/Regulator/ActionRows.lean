import ActionShell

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

open Angular
variable {ρ b : ℝ}

variable {T : Axis → Series Axis} (d : Recipe ρ b T)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1)

variable (p : 0 ≤ ρ) (e : ρ ≤ 1/128) (a : l.val * ρ ≤ 1/6656)


abbrev Densities (l : ℕ+) (M : Shape) := Edge l M → Series (Letter l M)
abbrev Mismatches (l : ℕ+) (M : Shape) := Site M × Axis → Series (Letter l M)

def incoming (β b : ℝ) (A : Field (fine l M) → ℝ) (L : Densities l M) :=
  ∀ (v : Letter l M → ℝ) hv,
    ∑ i, evaluate (unitPoint v hv) (L i) =
      ↑(normalizedAction β A (rawPoint (b • (jointCL l M v).2)))

def joined (τ : ℝ) (L : Densities l M) (D : Mismatches l M) :=
  Sum.elim (fun i => (l.val:ℝ) • L i) (fun i => τ⁻¹ • D i)

def placeAt (l : ℕ+) (M : Shape) : Edge l M ⊕ (Site M × Axis) → Scaled l M :=
  Sum.elim (fun i => scaledSite l i.1) (fun i => corner l M i.1)

theorem joined_read (hb : 0 < β) (L : Densities l M) (D : Mismatches l M)
    (a : incoming β b A L)
    (q : ∀ (v : Letter l M → ℝ) hv i, evaluate (unitPoint v hv) (D i) =
      ↑(defect (lag l M (rawPoint (b • (jointCL l M v).2))
        (lift (b • (jointCL l M v).1)) i))) :
    Models (joined τ L D) b β τ A := by
  intro z hz
  rw [Fintype.sum_sum_type]
  simp only [joined,Sum.elim_inl,Sum.elim_inr,map_smul,← smul_sum,a z hz,q z hz]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [energy,testCost,charge,distance,normalizedAction,Prod.smul_fst,Prod.smul_snd,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hn : (β:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hp : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.ne_zero
  field_simp


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
