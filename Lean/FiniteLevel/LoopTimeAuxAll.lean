import LoopTimeAuxRegular
/-!
# The exact enlarged trace identity through singular Wilson pivots
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open WilsonSlice
variable (B C W : T n → Mat I) (v w : T n → Matrix (X I) Unit ℂ)
    (u : T n → Matrix Unit (X I) ℂ)

theorem source_continuous : Continuous
    (fun A : T n → Mat I => sourceDet A C W v w u) := by
  let P (A : T n → Mat I) := fun t => WilsonSlice.pivot (A t) (C t) (W t)
  let Q (A : T n → Mat I) := fun t => WilsonSlice.incoming (A t) (C t)
  have a : Continuous P := continuous_pi fun t =>
    ((continuous_apply t).matrix_mul (continuous_const (y:=W t))).matrix_fromBlocks
      continuous_const continuous_const continuous_const
  have b : Continuous Q := continuous_pi fun t =>
    continuous_const.matrix_fromBlocks continuous_const continuous_const (continuous_apply t).neg
  have p : Continuous (fun A => V (P A) v) :=
    (continuous_pi fun t => ((continuous_apply t).comp a).matrix_mul
      (continuous_const (y:=v t))).matrix_blockDiagonal
  have q : Continuous (fun A => V (Q A) w) :=
    (continuous_pi fun t => ((continuous_apply t).comp b).matrix_mul
      (continuous_const (y:=w t))).matrix_blockDiagonal
  exact ((a.matrix_blockDiagonal.sub (b.matrix_blockDiagonal.matrix_mul
    continuous_const)).add (((p.sub q).matrix_mul continuous_const).matrix_mul
      continuous_const)).matrix_det

theorem source_identity (e : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (r : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, (B t).PosSemidef) :
    2 * sourceDet B C W v w u = lineTrace B C W v w u := by
  let A (s : ℝ) (t : T n) := B t + s • (1 : Mat I)
  have a : Continuous A := continuous_pi fun _ =>
    continuous_const.add (continuous_id.smul continuous_const)
  have z : A 0 = B := by ext t i j; simp [A]
  have p : Tendsto A (𝓝[>] 0) (𝓝 B) := z ▸ a.continuousWithinAt
  apply (isClosed_eq (continuous_const.mul (source_continuous C W v w u))
    (line_cont C W v w u)).mem_of_tendsto p
  exact eventually_mem_nhdsWithin.mono fun s hs =>
    source_regular (A s) C W v w u e d r (fun t => (SliceWeight.loosen _ (h t) hs).isUnit)

end Aux
end Charge

#print axioms Charge.Aux.source_continuous
#print axioms Charge.Aux.source_identity

end YMCS.Torus.WilsonLoop.Time
