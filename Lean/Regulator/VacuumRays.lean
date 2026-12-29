import CommonEnergy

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

lemma extremal_split {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : V →L[ℝ] V →L[ℝ] ℝ) (x y : V)
    (h : ∀ t : ℝ, D x x ≤ D (x+t • y) (x+t • y)) :
    D (x+y) (x+y) = D x x + D y y := by
  let a := D x y + D y x
  let b := D y y
  have k : IsLocalMin (fun t : ℝ => t^2*b + t*a) 0 := by
    refine Eventually.of_forall fun t => ?_
    have q := h t
    simp only [map_add,map_smul,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul] at q
    dsimp [a,b]
    linarith
  have p : HasDerivAt (fun t : ℝ => t^2*b + t*a) a 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b).add
      ((hasDerivAt_id' (0:ℝ)).mul_const a)
  have d : D x y + D y x = 0 := k.hasDerivAt_eq_zero p
  simp only [map_add,_root_.add_apply]
  linarith

def vac (l : ℕ+) (M : Shape) (β τ : ℝ) (C : Schur.Cov (fine l M))
    (z : Space M × Space2 l M) :=
  (l.val/β) * vacuumQ l M β τ C (vel z.1) z.2

include old
lemma vacuum_limit (z : Space M × Space2 l M) :
    Tendsto (fun t : ℝ => 2*(energy l M β τ A (t • z) - energy l M β τ A 0)/t^2)
      (𝓝[≠] 0) (𝓝 (vac l M β τ C z)) := by
  obtain ⟨_,_,e,d⟩ := tower_properties (data old).2.1
  have y := filled_jet (g := fun t : ℝ => t • z.2) (zero_smul _ z.2) (ray_linear z.2)
  have a := lift_jet (x := fun t : ℝ => t • z.1) (zero_smul _ z.1) (ray_linear z.1)
  refine ((joint_limit d τ y a).const_mul (l.val/β)).congr' (Eventually.of_forall fun t => ?_)
  simp only [energy]
  rw [test_zero e]
  simp only [testCost,Prod.smul_fst,Prod.smul_snd]
  ring

lemma minimum_linear :
    fderiv ℝ (energy l M β τ A) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  have k : HasDerivAt (fun t : ℝ => energy l M β τ A (t • z)) (0:ℝ) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have f : Tendsto (fun t : ℝ => t/2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}:Set ℝ)ᶜ)
        (a := (0:ℝ)) tendsto_id).div_const 2
    have v := (vacuum_limit old z).mul f
    rw [mul_zero] at v
    refine v.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    simp only [zero_add,zero_smul,smul_eq_mul]
    field_simp
  have r : HasFDerivAt (energy l M β τ A) (fderiv ℝ (energy l M β τ A) 0)
      ((0:ℝ) • z) := by
    rw [zero_smul]
    exact ((regular_energy old).differentiableAt (by simp)).hasFDerivAt
  have g : HasDerivAt (fun t : ℝ => energy l M β τ A (t • z)) (fderiv ℝ (energy l M β τ A) 0 z) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := energy l M β τ A)
      (l' := fderiv ℝ (energy l M β τ A) 0) 0 r (ray_linear z)
  exact g.unique k

theorem vacuum_hessian (z : Space M × Space2 l M) :
    fderiv ℝ (fderiv ℝ (energy l M β τ A)) 0 z z = vac l M β τ C z :=
  tendsto_nhds_unique (Stationary.ray (regular_energy old) (minimum_linear old) z)
    (vacuum_limit old z)

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
