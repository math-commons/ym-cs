import RebasedHessian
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


variable {E : Branch l M β τ P} {m H : ℝ}

theorem proxy_kinetic (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2) (hm : 0 < m) (n : Coercive l τ m H)
    (R : MixedRecipe b y) (h₁ : factor b y * σ < 1/2)
    (h₂ : drift l r y K * (factor b y * σ) ≤ m/2)
    {F : Entries l M → Series (Letter l M)}
    (f : JointBound g.le D b β τ P F) (k : AnchoredCost F g.le K (placeAt l M))
    (c : LocalChoice (rebase B₀ eqn) E q d g.le σ (b/4) t X)
    (ps : 0 < σ) (pb : 0 < b) (pq : 0 < q) (nn : 0 ≤ K) :
    Kinetic E (m/2) (H+m/2) q (r/4) (rowFee l r y K) := by
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  have bound (V) (v : Small q V) :=
    code_bound R.step ps pb p a c v
  have z (V) (v : Small q V) := (bound V v).trans_lt h₁
  have tiny (V) (v : Small q V) : ‖encode l M y (basePoint E V,0)‖ < 1 := by
    have b₀ := z V v
    rw [code_scale] at b₀
    linarith
  have u (V) (v : Small q V) := located R hb f.value pq c v (tiny V v)
  have e (V) (v : Small q V) :
      Stationary.block (Slice.physical E) (Vacuum.coord V,0) =
        SliceH β τ P (basePoint E V) :=
    physical_block c v (u V v) (regular_triple R hb f.value (tiny V v))
  refine ⟨⟨c.pair.same,c.pair.action,?_,c.pair.previous⟩,u,?_⟩
  · intro V v
    refine ⟨(c.pair.inside _ v).2.2.2.2.2.2.1,?_⟩
    have b₀ := u V v
    have j : 0 ≤ drift l r y K :=
      shell_nn l (half_pos g) (mul_nonneg (ps_pos R.step).le nn)
    have x := proxy_control R hb f.value k B₀ eqn old ht n (z V v) g nn
      ((mul_le_mul_of_nonneg_left (bound V v) j).trans h₂)
    have l₀ := form_at E (half_pos hm) (K := H+m/2) (Vacuum.coord V) b₀.2.2.2.1
      b₀.2.2.2.2 (by rw [e V v]; exact x)
    rwa [b₀.2.2.1] at l₀
  intro V v W
  apply moving_moment R hb f.value k (z V v) g nn
  intro x y
  rw [Comparison.unique_form E (u V v) W,Stationary.pairing,e V v]

end
end YMCS.Torus.Vacuum.Slice.Continuation
