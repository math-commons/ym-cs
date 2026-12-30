import WSignedWindows
/-! Every temporal midpoint excess is nonnegative, and their sum is the excess of the point autocorrelation. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

variable {β : ℝ} {a : ℕ} {u : ℤ}

def excessAt (N : Shape) (β : ℝ) (k a : ℕ) (u : ℤ) (χ : AddChar (Plane.Base N) ℂ) :=
  power (kernel N β k a u) χ + power (kernel N β k a ((N 2).val-u)) χ -
    2*power (kernel N β k a ((N 2).val/2)) χ

lemma chart_inj (N : Shape) : Function.Injective (chart N) := by
  intro x y e
  exact Prod.ext ((ZMod.toAddCircle_injective _ ) (congrArg Prod.fst e))
    ((ZMod.toAddCircle_injective _) (congrArg Prod.snd e))

lemma change_nonneg (p : Priced N β k a θ) (i : 0 < u) (j : u < (N 2).val)
    (χ : AddChar (Plane.Base N) ℂ) : 0 ≤ excessAt N β k a u χ := by
  let F : Area → ℂ := fun y => χ (Function.invFun (chart N) y)
  have r : weights N F = frequency χ := by
    funext x
    rw [weights,frequency]
    simp only [F,Function.leftInverse_invFun (chart_inj N) _]
  have e (v : ℤ) : (signal N β k a v F).re = power (kernel N β k a v) χ := by
    rw [signal,r,power,← mode_diagonal]
    rfl
  have b := midpoint p F i j
  simp only [e] at b
  exact sub_nonneg.mpr b

lemma all_changes (p : Priced N β k a θ) (i : 0 < u) (j : u < (N 2).val) :
    (∑ χ, excessAt N β k a u χ) =
      2*((kernel N β k a u 0).re-(kernel N β k a ((N 2).val/2) 0).re) := by
  have m (v : ℤ) (g : 0 ≤ v) (h : v < (N 2).val) :
      (∑ χ, power (kernel N β k a v) χ) = (kernel N β k a v 0).re :=
    mass (square_positive p.box p.inv p.live g h)
  have r := kernel_turn (N:=N) (a:=a) (β:=β) (k:=k) (t:=u) 0 0
  rw [sub_zero] at r
  simp only [excessAt,sum_sub_distrib,sum_add_distrib,← mul_sum,m _ i.le j,
    m ((N 2).val-u) (by omega) (by omega),m ((N 2).val/2) (by omega) (by omega),r]
  ring

#print axioms all_changes
#print axioms change_nonneg

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
