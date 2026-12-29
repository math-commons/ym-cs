import ScaleWindow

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

namespace Moving
variable (i j k : Slot l M)

def rawSeries (t η : ℝ) (X : Displacement l M) (i : Slot l M) :=
  responseLine B i.1 i.2 t + (η*t) • X i

variable (tiny : 0 < t) (a : 0 < η) (hb : 0 < β)
    (model : TrialIdentity B P U t η) (linkage : LocalScore W P)
    (c₁ : Rows loc (marks l M) hr (1/8) (P.force + extra W P.coefficient U))
    (y : Rows loc (rawMark l M) hr (1/2) Y)
    (k₁ : ClassicalTail.Stationary (P.force + extra W P.coefficient U) (half M) Y)

include tiny a hb model linkage c₁ y k₁ in
theorem shifted_read :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∀ i,
      evaluate (unitPoint u hu) (Y i) = (Propagation.displacement B t η u i:ℂ) := by
  have q := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B t η)
  have o : ∀ᶠ x : Slot l M → ℝ in 𝓝 0, ∀ i, |x i| ≤ 1/2 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto _).abs.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [(approaching B t η).eventually o,q.eventually linkage,
    trial_min B P U tiny a model hb] with v hx hy g
  intro hv
  have f := full_equation W P U v _ hv (fun i => (hx i).trans (by norm_num)) hy g
  exact compare_real hr v _ Y c₁ y k₁ hv hx f

def ReadsCenter (t : ℝ) (S : Displacement l M) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∀ i : Slot l M,
    evaluate (unitPoint u hu) (S i) = (selected B (atField t u) i.1 i.2:ℂ)

include tiny a hb model linkage c₁ y k₁ in
theorem center_read : ReadsCenter B t (rawSeries B t η Y) := by
  filter_upwards [shifted_read W hr B P U Y tiny a hb model linkage c₁ y k₁] with v f
  intro hv i
  rw [rawSeries,map_add,map_smul,f hv,line_read]
  rw [← map_smul,← map_smul]
  change (response B (atField t v) i.1 i.2 : ℂ) + _ = _
  rw [Complex.real_smul,Propagation.displacement,← Complex.ofReal_mul,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul,← Complex.ofReal_add]
  simp

include tiny a in
theorem raw_price {d : ℝ} (c : Rows loc (rawMark l M) hr d Y)
    (bound : ∀ j, derivativeRow (response B) r j ≤ E) :
    Rows loc (rawMark l M) hr (t*(E+η*d)) (rawSeries B t η Y) := by
  intro i
  refine (addCost _ _ _).trans ?_
  rw [scaleCost,abs_of_pos (by positivity)]
  exact (add_le_add ((line_price B i.1 i.2 hr tiny.le).trans
    (mul_le_mul_of_nonneg_left (bound i.1) tiny.le))
    (mul_le_mul_of_nonneg_left (c i) (by positivity))).trans (le_of_eq (by ring))

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
