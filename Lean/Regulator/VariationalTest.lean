import PatchContinuity
import LocalMinimum
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction Cells
noncomputable section
variable {M : Shape} {l : ℕ+}

variable {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)}
  {A : Field (Cells.fine l M) → ℝ}

lemma joint_unique (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    {v : Tangent M} {u w : Tangent (Cells.fine l M)}
    (hu : ∀ i, (Cells.grid l M).slice (components u i))
    (hw : ∀ i, (Cells.grid l M).slice (components w i))
    (h : joint l M β τ C v u ≤ joint l M β τ C v w)
    (e : joint l M β τ C v w = form (β/l.val) (Schur.step l M τ C) v) :
    components u = components w := by
  obtain ⟨hb,hc,_⟩ := Schur.history r
  have eq {b} (ee : joint l M β τ C v b = form (β/l.val) (Schur.step l M τ C) v)
      (i : Axis) : Schur.quadratic β τ C
        (normalized (β/l.val) (components v i)) (components b i) =
      Schur.action (Schur.step l M τ C) (normalized (β/l.val) (components v i)) := by
    have low (j) : Schur.value (β/l.val) (Schur.step l M τ C) (components v j) ≤
        Schur.block β τ C (components v j) (components b j) := by
      rw [Schur.physical hb ht]
      exact Schur.bound ht hc β _ _
    rw [← Schur.physical hb ht]
    exact ((sum_eq_sum_iff_of_le (fun j _ => low j)).mp ee.symm i (mem_univ _)).symm
  have eu := le_antisymm (h.trans_eq e) (joint_low r ht v u)
  exact funext fun i => Schur.unique hb ht hc (hu i) (hw i) (eq eu i) (eq e i)

lemma charge_one (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (Cells.fine l M) → ℝ) :
    charge l M β τ A 1 1 = A 1 := by
  have p := zero_of_jet (predict_jet (l := l) (M := M) (const_jet _))
  change predict l M 1 = 1 at p
  simp [charge,distance,lag,p,defect]

lemma joint_zero (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (ha : expands A β C) (hz : A 1 = 0) :
    joint l M β τ C 0 0 = form (β/l.val) (Schur.step l M τ C) 0 := by
  refine le_antisymm ?_ (joint_low r ht _ _)
  have e := joint_limit (M := M) (l := l) ha τ (const_jet _) (const_jet _)
  simp only [charge_one,hz,mul_zero,zero_div] at e
  have he : joint l M β τ C 0 0 = 0 := tendsto_nhds_unique e tendsto_const_nhds
  rw [he]
  exact sum_nonneg fun _ _ => Schur.cost_nonneg (Schur.pos_step ht (Schur.history r).2.1) _

/-- Compare along an arbitrary normalizing scale. The graph is used only
at selected sequence points. No derivative of an argmin is assumed. -/
theorem test {V : ℝ → Field M} {v : Tangent M} (hv : atIdentity V v)
    {U : ℝ → Field (Cells.fine l M)} {u : Tangent (Cells.fine l M)} (hu : atIdentity U u)
    (ha : expands A β C)
    {t s : ℕ → ℝ} {x : ℕ → Space (Cells.fine l M)}
    {c : ℝ} {w : Space (Cells.fine l M)}
    (hs : Tendsto s atTop (𝓝 0)) (ns : ∀ n, s n ≠ 0)
    (ht : Tendsto (fun n => (s n)⁻¹ * t n) atTop (𝓝 c))
    (hx : Tendsto (fun n => (s n)⁻¹ • x n) atTop (𝓝 w))
    (tree : ∀ᶠ n in atTop, OnTree l M (lift (x n)))
    (best : ∀ᶠ n in atTop, charge l M β τ A (V (t n)) (lift (x n)) ≤
      charge l M β τ A (V (t n)) (U (t n))) :
    (∀ i, (Cells.grid l M).slice (components (vel w) i)) ∧
      joint l M β τ C (c • v) (vel w) ≤ joint l M β τ C (c • v) (c • u) := by
  obtain ⟨g,σ,gz,d,hσ,_,eg⟩ := FiniteMin.graph s hs ns
    (fun n => (t n,x n)) (c,w) (ht.prodMk_nhds hx)
  let f := fun r => (g r).1
  let z := fun r => (g r).2
  have f0 : f 0 = 0 := congrArg Prod.fst gz
  have z0 : z 0 = 0 := congrArg Prod.snd gz
  rw [hasDerivAt_iff_tendsto_slope_zero,nhds_prod_eq] at d
  have fd : HasDerivAt f c 0 := hasDerivAt_iff_tendsto_slope_zero.mpr d.fst
  have zd : HasDerivAt z w 0 := hasDerivAt_iff_tendsto_slope_zero.mpr d.snd
  have nz : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall ns⟩
  have ef (n) : f (s n) = t (σ n) := congrArg Prod.fst (eg n)
  have ez (n) : z (s n) = x (σ n) := congrArg Prod.snd (eg n)
  have j := lift_jet z0 zd
  have k := rescale hv f0 fd
  constructor
  · refine tree_sequence j nz ?_
    filter_upwards [hσ.eventually tree] with n hn
    rw [ez]
    exact hn
  · refine le_of_tendsto_of_tendsto ((joint_limit ha τ j k).comp nz)
      ((joint_limit ha τ (rescale hu f0 fd) k).comp nz) ?_
    filter_upwards [hσ.eventually best] with n hn
    simp only [Function.comp_apply,ef,ez]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
      (sq_nonneg _)

end
end YMCS.Torus.Vacuum
