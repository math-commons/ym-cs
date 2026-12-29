import WardProfile
/-! Directional replacement, including the unchanged root as the
special case of zero potential. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
variable {I J : Type} {m : I → Shape} {U V W Z : ∀ i, Set (Scaled l (m i))}
    {u v w z : ∀ i, JointPoint l (m i)}
open Infinitesimal Assembly.Smoothing
variable {Q : ∀ i, Site (fine l (m i)) → Axis → ℝ}
    {f g h : ∀ i, Vars (fine l (m i))}
variable {f' g' h' t t' : ∀ i, Vars (fine l (m i))}

structure GaugePair (U : ∀ i, Set (Scaled l (m i)))
    (f g : ∀ i, Vars (fine l (m i))) : Prop where
  before : OnFine U f
  after : OnFine U g
  shift : ∃ Q, OnSites U Q ∧ ∀ i, g i - f i = Infinitesimal.gradient (Q i)

lemma GaugePair.of_right (a : OnFine U g) (k : OnSites U Q)
    (e : ∀ i, g i - f i = Infinitesimal.gradient (Q i)) : GaugePair U f g := by
  refine ⟨⟨a.hit,?_⟩,a,Q,k,e⟩
  have x : (fun i => g i - Infinitesimal.gradient (Q i)) = f := by
    funext i
    rw [← e,sub_sub_cancel]
  rw [← x]
  exact a.est.sub k.grad.est

lemma GaugePair.of_left (a : OnFine U f) (k : OnSites U Q)
    (e : ∀ i, g i - f i = Infinitesimal.gradient (Q i)) : GaugePair U f g := by
  refine ⟨a,⟨a.hit,?_⟩,Q,k,e⟩
  have x : (fun i => Infinitesimal.gradient (Q i) + f i) = g := by
    funext i
    rw [← e,sub_add_cancel]
  rw [← x]
  exact k.grad.est.add a.est

lemma GaugePair.pull (a : GaugePair U f g) (k : J → I) :
    GaugePair (fun j => U (k j)) (fun j => f (k j)) (fun j => g (k j)) := by
  obtain ⟨q,d,e⟩ := a.shift
  exact ⟨a.before.pull k,a.after.pull k,fun j => q (k j),d.pull k,fun j => e (k j)⟩

lemma GaugePair.refl (a : OnFine U f) : GaugePair U f f := by
  refine ⟨a,a,fun _ => 0,⟨a.hit,?_⟩,?_⟩
  · intro J y x c
    exact ⟨1,0,zero_lt_one,le_rfl,by simp⟩
  · intro i
    ext j
    simp [Infinitesimal.gradient]

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
