import SharedAction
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


variable {u v a : ℝ}

variable {P : Field (fine l M) → ℝ} (B₀ : Branch l M β τ A)
  (eqn : P =ᶠ[𝓝 1] A)
variable {m H : ℝ} {Q : Field M → ℝ} {E : Branch l M β τ P}


structure AtCore (B : Branch l M β τ A) (P : Field (fine l M) → ℝ) (Q : Field M → ℝ)
    (E : Branch l M β τ P) (q m H r D : ℝ) : Prop where
  germ : E.center =ᶠ[𝓝 1] B.center
  analytic : ∀ x : Space M, Small q (lift x) →
    FieldAt (fun y => E.center (lift y)) x
  kinetic : Kinetic E m H q r D
  output : ∀ V, Small q V → Q V = E.output V

theorem AtCore.pairs (p : AtCore B P Q E q m H r D) : Matches Q q := by
  intro V g a b
  rw [p.output _ a,p.output _ b,p.kinetic.matched.2.1 V g a b]

def CoreStep (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (K y m H D q : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ}
    {Q : Field M → ℝ},
    Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A,
    Proxy hr K y β A P → Proxy hr K y (β/l.val) B.output Q → Matches P q →
    ∃ E : Branch l M β τ P, AtCore B P Q E q m H (r/4) D

theorem advance_core (ht : 0 < τ) (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2)
    (hm : 0 < m) (n : Coercive l τ m H) (ky : 0 < y)
    (R : MixedRecipe b u) (h₁ : factor b u * σ < 1/2)
    (h₂ : drift l r u D * (factor b u * σ) ≤ m/2)
    (ps : 0 < σ) (le : σ ≤ 1) (pb : 0 < b) (pq : 0 < q) (nn : 0 ≤ D)
    (small : ∀ {N : Shape} {W : Field N}, Small q W → ‖Vacuum.coord W‖ < y)
    (old : Solved τ (fine l M) β C A) (h : Proxy g.le K y β A P)
    (o : Proxy g.le K y (β/l.val) B.output Q)
    {F : Entries l M → Series (Letter l M)}
    (f : JointBound g.le v b β τ P F) (k : AnchoredCost F g.le D (placeAt l M))
    (c : Chosen (rebase B h.germ) q d g.le σ (b/4) t X) :
    ∃ E : Branch l M β τ P,
      AtCore B P Q E q (m/2) (H+m/2) (r/4) (rowFee l r u D) := by
  let E := extended c.series c.positive
  have j : LocalChoice (rebase B h.germ) E q d g.le σ (b/4) t X :=
    ⟨c.series,c.valid,fun _ _ => rfl,c.pair⟩
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  have eq := chart_agrees c.series c.positive
  have an : ∀ x : Space M, Small q (lift x) →
      FieldAt (fun y => E.center (lift y)) x := by
    intro x y₀
    have w := c.valid _ y₀
    rw [inverse_coords] at w
    have a₁ : (fun y => E.center (lift y)) =
        rawPoint ∘ continued X (σ*(b/4)) t := by
      funext y
      change rawPoint (continued _ _ _ (Vacuum.coord (lift y))) = _
      rw [inverse_coords]
      rfl
    rw [a₁]
    have g₁ := continued_regular (X := X) x c.positive w
    exact fun e i j => (raw_regular _ e i j).comp x g₁
  refine ⟨E,eq,an,
    proxy_kinetic B h.germ old ht g p a hm n R h₁ h₂ f k j ps pb pq nn,?_⟩
  exact fun V w => share_links ky c.positive (by positivity) o
    (output_proxy h.germ f c.series ps le p a c.positive)
    (lt_min (small w) (c.valid V w)) (c.pair.inside _ w).2.2.1

end
end YMCS.Torus.Vacuum.Slice.Continuation
