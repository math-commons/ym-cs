import VacuumRays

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

variable (ht : 0 < τ)

def leading (B : Branch l M β τ A) (C : Schur.Cov (fine l M))
    (b η : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  (b^2)⁻¹/2 * vac l M β τ C (view B b η u x)

include old ht in
theorem orthogonal (v : Space M) (Y : Space2 l M) :
    vac l M β τ C (v,response B v + Y) =
    vac l M β τ C (v,response B v) + vac l M β τ C (0,Y) := by
  let x := (v,response B v)
  let y := ((0:Space M),Y)
  let D := fderiv ℝ (fderiv ℝ (energy l M β τ A)) 0
  have z (t : ℝ) : x + t • y = (v,response B v + t • Y) := by simp [x,y]
  have q : ∀ t : ℝ, D x x ≤ D (x+t • y) (x+t • y) := by
    intro t
    have g := (Schur.history (tower_properties (data old).2.1).1).1
    unfold D
    rw [vacuum_hessian old,vacuum_hessian old,z]
    exact mul_le_mul_of_nonneg_left (actual_minimum B old ht v _) (by positivity)
  have e := extremal_split D x y q
  unfold D at e
  rw [vacuum_hessian old,vacuum_hessian old,vacuum_hessian old] at e
  have n : x+y = (v,response B v + Y) := by simp [x,y]
  rw [n] at e
  exact e

include old ht in
theorem leading_split :
    leading B C b η u x = leading B C b η u 0 + leading B C b η 0 x := by
  have y : vector (0:Slot l M → ℝ) = 0 := rfl
  simp only [leading,view,highField,y,smul_zero,add_zero,atField,map_zero,zero_add]
  rw [orthogonal B old ht,mul_add]

lemma view_ray (t : ℝ) :
    view B b η (t • u) (t • x) = t • view B b η u x := by
  have j : atField b (t • u) = t • atField b u := by
    rw [atField,map_smul,smul_comm,atField]
  have p : vector (t • x) = t • vector x := rfl
  rw [view,view,highField,highField,j,p,map_smul,smul_comm (η*b)]
  simp only [Prod.smul_mk,smul_add]

include old in
theorem leading_limit :
    Tendsto (fun t : ℝ => (trial B b η (t • u) (t • x) : ℂ)/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (leading B C b η u x : ℂ)) := by
  have e : energy l M β τ A 0 = 0 := by
    rw [energy,test_zero (tower_properties (data old).2.1).2.2.1,mul_zero]
  have k := (vacuum_limit old (view B b η u x)).const_mul ((b^2)⁻¹/2)
  refine ((Complex.continuous_ofReal.tendsto _).comp k).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,trial,view_ray,e,sub_zero,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
