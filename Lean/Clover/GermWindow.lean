import GermFiber
/-!
# Matching a physical fiber to a different analytic representative
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}


variable {A₀ A₁ P : Field (fine l M) → ℝ} {B : Branch l M β 1 A₀}
  {E : Branch l M β 1 P} {U : Branch l M β 1 A₁} {z b u q a s D ε : ℝ}
  {hr : 0 ≤ r} {L : Layer t} {X : Slot l M → OutputSeries M}
  {W : Comparison.Window l M} {ag : A₁ =ᶠ[𝓝 1] A₀}

theorem AtCore.recenter (c : AtCore B P Q E q m H z D)
    (v : LocalChoice (rebase B ag) U L.next.q L.d hr L.σ (L.b/4) t X)
    (pt : 0 < t) (ps : 0 < s)
    (inside : ∀ {x : Space M}, ‖x‖ < s → Small q (lift x))
    (valid : ∀ {x : Space M}, ‖x‖ < s → Small L.next.q (lift x))
    {x : Space M} (hx : ‖x‖ < s) :
    E.center (lift x) = U.center (lift x) := by
  let f := rawPoint ∘ continued X (L.σ*(L.b/4)) t
  have pp : 0 < L.σ*(L.b/4)*t :=
    mul_pos (mul_pos L.factor (div_pos L.input (by norm_num))) pt
  have analytic (y : Space M) (hy : ‖y‖ < s) : FieldAt f y := by
    have w := v.valid _ (valid hy)
    rw [inverse_coords] at w
    have d := continued_regular (X := X) y pp w
    exact fun e i j => (raw_regular _ e i j).comp y d
  rw [v.center _ (valid hx),choose,inverse_coords]
  exact c.agrees ps inside analytic (raw_agrees ag v.series pp) hx

theorem AtCore.recut (c : AtCore B P Q E q m H z D)
    (v : LocalChoice (rebase B ag) U L.next.q L.d hr L.σ (L.b/4) t X)
    (pt : 0 < t) (pb : 0 < b) (bs : b < s)
    (inside : ∀ {x : Space M}, ‖x‖ < s → Small (min (q/2) (min L.next.q u)) (lift x))
    (pq : 0 < q)
    (valid : ∀ V : Field M, Small u V → A₁ =ᶠ[𝓝 (E.center V)] P)
    (physical : YMCS.Level.PureGuard.Physical E W (q/2) ε δ) :
    ExactDisk U W b ε δ := by
  intro x hx
  have hit := in_window pb hx bs
  have eq := c.recenter v pt (pb.trans bs)
    (fun h => small_mono (inside h) ((min_le_left _ _).trans (half_le_self pq.le)))
    (fun h => small_mono (inside h) ((min_le_right _ _).trans (min_le_left _ _))) hit
  have window := physical _ (small_mono (inside hit) (min_le_left _ _))
  have germ := valid _ (small_mono (inside hit) ((min_le_right _ _).trans (min_le_right _ _)))
  rw [eq] at window germ
  exact swap_fiber germ window

theorem fresh_output {C : Schur.Cov (fine l M)}
    (old : Solved 1 (fine l M) β C A₁)
    (U : Branch l M β 1 A₁) (B : Branch l M β 1 A₀) (ag : A₁ =ᶠ[𝓝 1] A₀) :
    U.output =ᶠ[𝓝 1] B.output := by
  refine Filter.EventuallyEq.trans ?_ (same_price B ag)
  filter_upwards [Combined.Axial.branch_same old one_pos U (rebase B ag)] with V hv
  exact congrArg (charge _ _ _ _ _ V) hv

#print axioms AtCore.recut
#print axioms fresh_output

end
end YMCS.Torus.Vacuum.Slice.Continuation
