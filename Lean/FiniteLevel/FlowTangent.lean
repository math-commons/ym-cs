import FlowApproximate
/-!
# Every sufficiently fine mesh has a nearby coupling matching the continuum force
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

def penalty (k : ℤ) (n m : ℕ) (x d : ℝ) (j : ℕ) (y : ℝ) :=
    |y-x| + |grad k n m j y - d|

lemma penalty_cont (k : ℤ) (n m : ℕ) (x d : ℝ) (j : ℕ) :
    ContinuousOn (penalty k n m x d j) (Set.Icc 1 2) := by
  have h : ContinuousOn (grad k n m j) (Set.Icc 1 2) :=
    fun _ y => (curve_at _ _ _ _ y).continuousAt.continuousWithinAt
  exact (continuousOn_id.sub continuousOn_const).abs.add (h.sub continuousOn_const).abs

lemma fixed_limit (p : Candidate 1 l P) (n m : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    Tendsto (fun j => logRatio l n m j x) atTop (𝓝 (shapeValue P n m x)) :=
  path_limit p n m tendsto_id (fun _ => h) tendsto_const_nhds h

theorem tangent (p : Candidate 1 l P) (n m : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∃ z ∈ Set.Icc (1:ℝ) 2,
      penalty l n m x (force P n m x) j z < δ := by
  obtain ⟨y,b,u,q,d⟩ := near_slope (physical_derivative p n m (zero_lt_one.trans_le h.1))
    h (half_pos e)
  have w := (((fixed_limit p n m b).sub (fixed_limit p n m h)).div_const (y-x)).sub_const
    (force P n m x)
  filter_upwards [w.abs.eventually_lt_const d] with j g
  obtain ⟨z,f,r,t⟩ := lattice_point (fun _ a => first l n m j a) h b u
  refine ⟨z,f,?_⟩
  rw [penalty,t]
  exact (add_lt_add (r.trans_lt q) g).trans_eq (add_halves _)

#print axioms penalty_cont
#print axioms fixed_limit
#print axioms tangent

end YMCS.Marked.FiniteLevel.Flow
