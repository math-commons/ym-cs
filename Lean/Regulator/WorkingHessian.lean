import KineticControl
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

variable {E : Branch l M β τ A} {m H : ℝ} {s : Layer t}

structure Kinetic (E : Branch l M β τ A) (m H q r D : ℝ) : Prop where
  matched : Matched E m H q
  localAt : ∀ V, Small q V → Comparison.Location E V
  weighted : ∀ V, Small q V → ∀ W : Form (bare l M τ (normalizedAction β A) V (E.center V)),
    Moment (anchor l M) W.op r D

theorem working_hessian (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2) (hm : 0 < m) (n : Coercive l τ m H)
    (R : MixedRecipe s.b y) (h : FitsHessian l r m s y)
    (w : Carries g.le t s C B E) :
    Kinetic E (m/2) (H+m/2) s.next.q (r/4) (rowFee l r y s.cost) := by
  obtain ⟨⟨F,f,k⟩,⟨X,c⟩,_⟩ := w
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  have bound (V) (v : Small s.next.q V) :=
    code_bound R.step s.factor s.input p a c v
  have z (V) (v : Small s.next.q V) := (bound V v).trans_lt h.1
  have tiny (V) (v : Small s.next.q V) : ‖encode l M y (basePoint E V,0)‖ < 1 := by
    have b₀ := z V v
    rw [code_scale] at b₀
    linarith
  have u (V) (v : Small s.next.q V) := located R hb f.value s.next.real c v (tiny V v)
  have e (V) (v : Small s.next.q V) :
      Stationary.block (Slice.physical E) (Vacuum.coord V,0) =
        SliceH β τ A (basePoint E V) :=
    physical_block c v (u V v) (regular_triple R hb f.value (tiny V v))
  refine ⟨⟨c.pair.same,c.pair.action,?_,c.pair.previous⟩,u,?_⟩
  · intro V v
    refine ⟨(c.pair.inside _ v).2.2.2.2.2.2.1,?_⟩
    have b₀ := u V v
    have j : 0 ≤ drift l r y s.cost :=
      shell_nn l (half_pos g) (mul_nonneg (ps_pos R.step).le s.charge)
    have x := moving_control R hb f.value k E old ht n (z V v) g s.charge
      ((mul_le_mul_of_nonneg_left (bound V v) j).trans h.2)
    have l₀ := form_at E (half_pos hm) (K := H+m/2) (Vacuum.coord V) b₀.2.2.2.1
      b₀.2.2.2.2 (by rw [e V v]; exact x)
    rwa [b₀.2.2.1] at l₀
  intro V v W
  apply moving_moment R hb f.value k (z V v) g s.charge
  intro x y
  rw [Comparison.unique_form E (u V v) W,Stationary.pairing,e V v]

end
end YMCS.Torus.Vacuum.Slice.Continuation
