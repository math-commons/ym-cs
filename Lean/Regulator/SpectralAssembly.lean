import MatrixAllowance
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving
variable {Z : SeriesMat l M} {T₀ : Op l M} {Λ θ L D₀ : ℝ}

/-- The same energy and selected center feed the classical, determinant
and fluctuation terms. -/
structure Realization (g : 0 < r) (w : MatrixAllowance l r m H s)
    (B E : Branch l M β τ A) where
  F : Entries l M → Series (Letter l M)
  X : Slot l M → OutputSeries M
  joint : JointBound g.le s.bound s.b β τ A F
  price : AnchoredCost F g.le s.cost (placeAt l M)
  choice : LocalChoice B E s.next.q s.d g.le s.σ (s.b/4) t X
  center : Kinetic E (m/2) (H+m/2) s.next.q (r/4) (rowFee l r w.y s.cost)

variable {g : 0 < r}
theorem realize_step (w : MatrixAllowance l r m H s)
    (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (p : 0 < t) (a : t ≤ 1/2) (hm : 0 < m) (n : Coercive l τ m H)
    (u : Carries g.le t s C B E) : Nonempty (Realization g w B E) := by
  have j := working_hessian old ht g p a hm n w.recipe w.fit u
  obtain ⟨⟨F,f,k⟩,⟨X,c⟩,_⟩ := u
  exact ⟨⟨F,X,f,k,c,j⟩⟩

namespace Realization
variable {w : MatrixAllowance l r m H s} (j : Realization g w B E)
    (hb : 0 < β) (p : 0 < t) (a : t ≤ 1/2)
    (hm : 0 < m) (hh : 0 < H) (pd : 0 < d) (le : d ≤ w.cap)

def matrix (d : ℝ) := expandAt d (HessianAt w.recipe j.F j.X s.σ t)
include hb p a pd le

theorem read_forms :
    ReadsForms E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) :=
  read_smaller w.recipe hb j.joint.value p a j.choice w.fit j.center pd
    (le.trans w.small) (w.contained p pd le)

include hm hh in
theorem spectrum :
    Spectral E (halfWidth s*d) (m/2) (H+m/2) w.L w.ratio w.ha.le (j.matrix d) := by
  have f := j.read_forms hb p a pd le
  have k := add_pos hh (half_pos hm)
  refine spectral w.ha.le E (half_pos hm) k (Eventually.of_forall f) w.lp.le
    w.ratio_pos.le w.ratio_lt ?_
  obtain ⟨T,sy,b,z,h⟩ := vacuum_matrix w.recipe hb j.joint.value p a j.choice w.fit j.center
  have q₁ := w.powers T sy b z
  have n := mul_nonneg (ps_pos w.recipe.step).le s.charge
  have cost := hessian_matrix w.recipe j.price j.choice.series s.factor p a w.fit.1
    g w.ha.le w.le s.charge
  have n₀ := shell_nn l (show 0 < r/4 by positivity) n
  have u : Propagation.Box (0 : AngleSlot M → ℝ) := by intro i; simp
  exact disk_powers pd (le.trans w.small) k n₀ w.lp.le w.tn (w.room _ pd le) cost u (h u) q₁

include hm hh in
theorem roots :
    ∃ V, RootSum (H+m/2) (j.matrix d) V ∧
      YMCS.KernelRows.Rows (geo l M w.ha.le) V w.rootFee ∧
      ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V := by
  obtain ⟨V,e,k,_⟩ := (j.spectrum hb p a hm hh pd le).root
  exact ⟨V,e,k,read_on_disk (half_pos hm) (add_pos hh (half_pos hm))
    (j.read_forms hb p a pd le) e⟩
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
