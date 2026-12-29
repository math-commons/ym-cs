import ThreeLinks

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

lemma get_ray (v : Triple) :
    HasDerivAt (fun t : ℝ => Angular.get (product (t • v))) (slope v) 0 := by
  let U (t : ℝ) := product (t • v)
  have z : U 0 = 1 := by simp [U,product_zero]
  have m (i j : Color) : HasDerivAt (fun t => (U t).val i j) (algebra (slope v) i j) 0 :=
    (product_jet v).2 i j
  have a : HasDerivAt (fun t : ℝ => ((U t).val 0 0).re) 0 0 := by
    simpa [algebra] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 0)
  have b (i : Axis) : HasDerivAt (fun t : ℝ => (color (U t).val i).re) (slope v i) 0 := by
    fin_cases i
    · simpa [algebra,color] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 0)
    · simpa [algebra,color] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 1)
    · simpa [algebra,color] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 1)
  apply hasDerivAt_pi.mpr
  intro i
  have h := (a.inv (by simp [z])).mul (b i)
  simpa [Angular.get,z] using! h

theorem derivative (k : Axis) (v : Triple) :
    fderiv ℝ (component k) 0 v = (slope v k:ℂ) := by
  have a : HasFDerivAt (component k) (fderiv ℝ (component k) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact ((smooth k).differentiableAt (by simp)).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => component k (t • v)) (fderiv ℝ (component k) 0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := component k) (l' := fderiv ℝ (component k) 0) 0 a (ray_linear v)
  exact h.unique (hasDerivAt_pi.mp (get_ray v) k).ofReal_comp

lemma recover : ∀ᶠ v in 𝓝 (0:Triple), link (Angular.get (product v)) = product v := by
  let N : Shape := fun _ => 1
  have q : Tendsto (fun v => (fun _ => product v : Field N)) (𝓝 0) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => near
  exact (q.eventually recover_near).mono fun _ h => congrFun h (0,0)

theorem recipe :
    ∃ a : ℝ, 0 < a ∧ ∀ k, ∃ F, ‖F‖ ≤ 1 ∧ YMCS.LocalTaylor.Realizes (component k) a F := by
  have k (j) : ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∃ F, ‖F‖ ≤ 1 ∧ YMCS.LocalTaylor.Realizes (component j) a F := by
    obtain ⟨R,p,f⟩ := YMCS.LocalTaylor.small_cube (smooth j) (vanish j) one_pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),self_mem_nhdsWithin]
      with b hb x using f b (le_of_lt x) hb.le
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (eventually_all.mpr k)).exists

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
