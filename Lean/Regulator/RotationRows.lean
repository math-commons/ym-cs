import RotationTail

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

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

variable {a : ℝ} {k : Axis} {T : Series Index}
    (ha : 0 < a) (he : 0 < E) (hb : 0 < b)

variable {I Y : Type} [PseudoMetricSpace Y] [Finite Y] (q : I → Y) (y : Y)
    (Z : Index → Series I) (z : Room a E b)
    (f : ∀ i, cost (w q hr {y}) (Z i) ≤ E)

def attach (Z : Index → Series I) (a E b : ℝ) (T : Series Index) :=
  subst (residual a E b T) (E⁻¹ • Z)

include he f in
lemma unit_cost (i : Index) :
    cost (w q hr {y}) ((E⁻¹ • Z) i) ≤ 1 := by
  rw [Pi.smul_apply,scaleCost,abs_of_pos (inv_pos.mpr he)]
  exact (mul_le_mul_of_nonneg_left (f i) (inv_pos.mpr he).le).trans_eq (inv_mul_cancel₀ he.ne')

include ha he hb z in
theorem order (g : ∀ i, Starts 1 (Z i)) :
    Starts 2 (attach Z a E b T) :=
  (tail_order ha he hb z T).substitute (fun i => (g i).times _)

include ha he hb z f in
theorem cost_attach (p : ‖T‖ ≤ 1) :
    cost (w q hr {y}) (attach Z a E b T) ≤ 1/2 := by
  have t := (controls q hr {y} (fun _ => y) (residual a E b T)
    (E⁻¹ • Z) (by simp) (unit_cost hr he q y Z f)).2
  exact t.trans (by simpa using (norm_tail ha he hb z p).trans z.2)

variable {u : I → ℝ} (hu : Box u) (v : Triple)
    (g : ∀ i, evaluateReal (Z i) u = (v i:ℂ))

include he f hu g in
lemma unit_read : Box (E⁻¹ • v) ∧
    ∀ i, evaluate (unitPoint u hu) ((E⁻¹ • Z) i) = ((E⁻¹ • v) i:ℂ) := by
  have p (i) : evaluate (unitPoint u hu) ((E⁻¹ • Z) i) = ((E⁻¹ • v) i:ℂ) := by
    rw [Pi.smul_apply,map_smul,← eval_eq,g,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.real_smul]
  refine ⟨fun i => ?_,p⟩
  have t := (contract (unitPoint u hu) _).trans
    ((boundNorm _ _).trans (unit_cost hr he q y Z f i))
  change ‖evaluate _ _‖ ≤ 1 at t
  rw [p,Complex.norm_real,Real.norm_eq_abs] at t
  exact t

include ha he hb z f hu g in
theorem read_attach (w : YMCS.LocalTaylor.Realizes (component k) a T) :
    evaluateReal (attach Z a E b T) u =
      b⁻¹ • (Angular.get (product (b • v)) k : ℂ) - (slope v k : ℂ) := by
  obtain ⟨v₁,v₂⟩ := unit_read hr he q y Z f hu v g
  rw [attach,apply_rows (fun i => (boundNorm _ _).trans (unit_cost hr he q y Z f i)) hu v₁ v₂,
    eval_eq _ _ v₁,tail_value ha he hb z w v v₁]

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
