import LoopTimeBarEstimate
/-!
# Stationarity and transverse contraction of general rectangular traces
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

lemma run_slide (i : Axis) (x v : Site N) (n : ℕ) (U : Field N) :
    run i (Rigid.slide v U) x n = run i U (Rigid.addr v x) n := by
  induction n generalizing x with
  | zero => rw [run_zero,run_zero]
  | succ n h => rw [succ,succ,h,Rigid.addr_step];rfl

lemma reach_slide (i : Axis) (x v : Site N) (n : ℕ) :
    reach i (Rigid.addr v x) n = Rigid.addr v (reach i x n) := by
  change reach i (x+v) n = reach i x n + v
  unfold reach;abel

def row (β : ℝ) (l : ℕ) (i j : Axis) (s : ℕ) (N : Shape) (n : ℕ) :=
  (expectation β l (rectangle (0:Site N) i j n s).value).re

lemma start (β : ℝ) (l : ℕ) (i j : Axis) (s : ℕ) (x : Site N) (n : ℕ) :
    (expectation β l (rectangle x i j n s).value).re = row β l i j s N n := by
  have a : Integrable (fun U => density β l U * (rectangle (0:Site N) i j n s).value U)
      (prior N) := ((density_continuous β l).mul (Contour.continuous _)).integrable_of_hasCompactSupport
        (μ:=prior N) (.of_compactSpace _)
  unfold row expectation
  conv_rhs => rw [← Momentum.rearranged (Rigid.slide_law x) a]
  have r : Rigid.addr x 0 = x := zero_add _
  simp only [invariant_density,Contour.value,rect,run_slide,← reach_slide,r]

lemma run_trans (a : i ≠ k) (U V : Field N) (x : Site N)
    (q : ∀ (y : Site N) (r : Axis), y k = x k → r ≠ k → U (y,r) = V (y,r)) (n : ℕ) :
    run i U x n = run i V x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have d : Torus.step x i k = x k := by simp [Torus.step,Ne.symm a]
    rw [succ,succ,q x i rfl a,ih _ (fun y r z => q y r (z.trans d))]

lemma other (a : i ≠ k) (x : Site N) (n : ℕ) : reach i x n k = x k := by
  simp [reach,Ne.symm a]

lemma short (d : EvenBox N) (β : ℝ) (l : ℕ) (i j : Axis) (s n : ℕ) :
    |row β l i j s N n| ≤ 1 := by
  obtain ⟨k,a,b⟩ := (by decide : ∀ i j : Axis, ∃ k, i ≠ k ∧ j ≠ k) i j
  let X := rectangle (0:Site N) i j n s
  have y : ∀ U V : Field N, (∀ (x : Site N) (r : Axis), x k = (0:Site N) k → r ≠ k → U (x,r) = V (x,r)) →
      X.value U = X.value V := by
    intro U V h
    unfold X
    rw [Contour.value,Contour.value,rect,rect,run_trans a U V _ h,run_trans b U V _ h,
      run_trans b U V (reach i 0 n) (fun x r z => h x r (z.trans (other a 0 n))),
      run_trans a U V (reach j 0 s) (fun x r z => h x r (z.trans (other b 0 s)))]
  let F : Layer N k := ⟨0,X.value,X.continuous,X.bound,y⟩
  have w : Layer.eval [F] = X.value := funext fun U => by
    rw [Layer.cons,Layer.nil,mul_one]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [w] using Layer.expectation_bound d β (l:ℤ) [F]

end Tile

#print axioms Tile.run_slide
#print axioms Tile.reach_slide
#print axioms Tile.start
#print axioms Tile.run_trans
#print axioms Tile.other
#print axioms Tile.short

end YMCS.Torus.WilsonLoop.Time
