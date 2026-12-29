import WorkingHessian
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

open Comparison Comparison.Window
variable {E : Branch l M β τ A} {m H α : ℝ}

def Rooted (E : Branch l M β τ A) (q α K : ℝ) :=
  ∀ V, Small q V → ∀ W : Form (Slice.bare l M τ (normalizedAction β A) V (E.center V)),
    Moment (anchor l M) (HighForm.root W.symm) α K

theorem choose_root (l : ℕ+) (hm : 0 < m) (hp : 0 < H) (g : 0 < r) (n : 0 ≤ D) :
    ∃ α K : ℝ, 0 < α ∧ 0 < K ∧
    ∀ {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ} {E : Branch l M β τ A} {q : ℝ},
      Kinetic E m H q r D → Rooted E q α K := by
  obtain ⟨a,d⟩ := decay_exists hm hp
  obtain ⟨L,α,θ,s⟩ := choose_split hm (add_pos hp hm) g (1+(H+m)⁻¹ * D)
  have v := shell_pos l s.pos
  have z := sub_pos.mpr s.hi
  refine ⟨α,longCost l m H α θ,s.pos,by unfold longCost; positivity,?_⟩
  intro N β τ A E q h V x W
  obtain ⟨U,u⟩ := (h.matched.2.2.1 V x).2
  have c : Controls m H W := by rwa [form_unique W U]
  exact long_whitening d c g n s (h.weighted V x W)

lemma bounded_offset {F : Space2 l M → ℝ} {W : Form F}
    (h : Moment (anchor l M) (HighForm.root W.symm) α K) (g : 0 < α)
    (p : 0 < t) (z : 0 ≤ d) {X : Modes l M} (x : X ∈ balls l M (d/t)) (j : Free l M) :
    ‖offset W t X j‖ ≤ K * d := by
  have f (i : Free l M) : ‖X i‖ ≤ Real.exp (α * dist (anchor l M j) (anchor l M i)) * (d/t) :=
    (x i).trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp (mul_nonneg g.le dist_nonneg)))
  have e := h j (WithLp.toLp 2 X) (d/t) f
  rw [offset,PiLp.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left e p.le).trans_eq (by field_simp)

end
end YMCS.Torus.Vacuum.Slice.Continuation
