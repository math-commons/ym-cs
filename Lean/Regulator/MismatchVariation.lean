import WilsonVariation
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! The actual compact link mismatch after one normalized prediction.
Its quadratic limit uses β from the input lattice. -/

def lag (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) (V : Field M) : Field M :=
  fun e => V e * (predict l M U e)⁻¹

lemma lag_jet {U : ℝ → Field (Cells.fine l M)} {u : Tangent (Cells.fine l M)}
    {V : ℝ → Field M} {v : Tangent M} (hu : atIdentity U u) (hv : atIdentity V v) :
    atIdentity (fun t => lag l M (U t) (V t)) (v - linearMean l M u) := by
  intro e
  rw [Pi.sub_apply,sub_eq_add_neg]
  exact Prediction.prod (hv e) (Prediction.inverse (predict_jet hu e))

def distance (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) (V : Field M) :=
  ∑ i : Axis, ∑ x : Site M, defect (lag l M U V (x,i))

lemma link_form {U : ℝ → Field M} {u : Tangent M} (hu : atIdentity U u) :
    Tendsto (fun t : ℝ => 2 * (∑ i, ∑ x, defect (U t (x,i))) / t^2)
      (𝓝[≠] 0) (𝓝 (∑ c, Schur.links (components u c))) := by
  have e := tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun x _ =>
    variation (hu (x,i))))
  have h (i : Axis) :
      ∑ x, ∑ c, Complex.normSq (color (u (x,i)) c) =
        ∑ c, ∑ x, Complex.normSq (color (u (x,i)) c) := sum_comm
  simp_rw [h] at e
  rw [show ∑ c, Schur.links (components u c) =
       ∑ i, ∑ c, ∑ x, Complex.normSq (color (u (x,i)) c) from sum_comm]
  simpa only [← sum_div,← mul_sum] using e

lemma components_sub (v u : Tangent M) (i : Axis) :
    components (v-u) i = components v i - components u i := by
  funext x a
  exact color_sub _ _ _

theorem mismatch {U : ℝ → Field (Cells.fine l M)} {u : Tangent (Cells.fine l M)}
    {V : ℝ → Field M} {v : Tangent M} (hu : atIdentity U u) (hv : atIdentity V v) :
    Tendsto (fun t : ℝ => 2 * distance l M (U t) (V t) / t^2)
      (𝓝[≠] 0) (𝓝 (∑ c, Schur.links (components v c - (Cells.grid l M).full (components u c)))) := by
  simpa only [distance,components_sub,color_mean] using link_form (lag_jet hu hv)

def form (β : ℝ) (C : Schur.Cov M) (v : Tangent M) :=
  ∑ i, Schur.value β C (components v i)

def expands (A : Field M → ℝ) (β : ℝ) (C : Schur.Cov M) :=
  ∀ (U : ℝ → Field M) (u : Tangent M), atIdentity U u →
    Tendsto (fun t : ℝ => 2 * A (U t) / t^2) (𝓝[≠] 0) (𝓝 (form β C u))

theorem bare_expands {β : ℝ} (hb : 0 < β) (M : Shape) :
    expands (fun U : Field M => β * energy U) β (Schur.wilson M) :=
  fun _ _ h => compact_wilson h hb

def charge (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (Cells.fine l M) → ℝ)
    (V : Field M) (U : Field (Cells.fine l M)) := A U + β/l.val/τ * distance l M U V

def joint (l : ℕ+) (M : Shape) (β τ : ℝ) (C : Schur.Cov (Cells.fine l M))
    (v : Tangent M) (u : Tangent (Cells.fine l M)) :=
  ∑ c, Schur.block β τ C (components v c) (components u c)

theorem joint_limit {β : ℝ} {C : Schur.Cov (Cells.fine l M)} {A : Field (Cells.fine l M) → ℝ}
    (ha : expands A β C) (τ : ℝ)
    {U : ℝ → Field (Cells.fine l M)} {u : Tangent (Cells.fine l M)}
    {V : ℝ → Field M} {v : Tangent M} (hu : atIdentity U u) (hv : atIdentity V v) :
    Tendsto (fun t : ℝ => 2 * charge l M β τ A (V t) (U t) / t^2)
      (𝓝[≠] 0) (𝓝 (joint l M β τ C v u)) := by
  have e := (ha U u hu).add ((mismatch hu hv).const_mul (β/l.val/τ))
  simp only [joint,Schur.block,sum_add_distrib,← mul_sum]
  refine e.congr' (Eventually.of_forall fun t => ?_)
  unfold charge
  ring

end
end YMCS.Torus.Vacuum
