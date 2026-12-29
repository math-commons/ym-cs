import LevelMicroCorner
/-!
# Summing plaquette charges at the block corners without divisibility
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
def choices (m : ℕ) := Fintype.card (Axis → Fin m)

def offsetSite (M : Shape) (j : Axis → Fin m) : Site M := fun i => ↑(j i).val

lemma sum_repeated (hm : 0 < m) (f : Site M → ℝ) (nn : ∀ x, 0 ≤ f x) :
    ∑ x, f (corner m x) ≤ choices m * ∑ x, f x := by
  have p (x : Site M) : f (corner m x) ≤ ∑ j : Axis → Fin m, f (x-offsetSite M j) := by
    let j : Axis → Fin m := fun i => ⟨offset m (x i),Nat.mod_lt _ hm⟩
    exact single_le_sum (s:=univ) (f:=fun k : Axis → Fin m => f (x-offsetSite M k))
      (fun _ _ => nn _) (mem_univ j)
  refine (sum_le_sum fun x _ => p x).trans_eq ?_
  rw [sum_comm]
  have k (j : Axis → Fin m) : ∑ x, f (x-offsetSite M j) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.subRight (offsetSite M j)) f
  simp only [k,sum_const,nsmul_eq_mul,card_univ,choices]

theorem charge_bound (hm : 0 < m) (U : Field M) :
    ∑ x, Tent.charge U (corner m x) 1 ≤
      (choices m * Mixed.volume 1 * 4) * energy U := by
  refine (sum_repeated hm (fun x => Tent.charge U x 1) (fun x => Tent.charge_nn _ _ _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (Tent.bill U zero_lt_one)
    (Nat.cast_nonneg _)).trans_eq (by ring)

#print axioms charge_bound

end Micro

end YMCS.Level.PureGuard
