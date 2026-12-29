import DoubleLocalTest
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable {b E : ℝ} {a : Double M N} {height : Tall m M}
  {p : 0 ≤ b} {f : Modes l M → ℝ} {g : Modes l N → ℝ}

def SiteBound (a : Double M N) (R price : ℝ) (f : Modes l M → ℝ) (g : Modes l N → ℝ) :=
  ∀ (o : Slice.Free l N) (φ : Colour.Triple → ℝ), LipschitzWith 1 φ →
    (∀ z, ‖z‖ ≤ R → 0 ≤ φ z ∧ φ z ≤ 1) →
    |Gibbs.integralMean volume R f (fun x => φ (x (a.slot o))) -
       Gibbs.integralMean volume R g (fun x => φ (x o))| ≤ price

theorem LocalTests.site (z : LocalTests a height b R E p f g) :
    SiteBound a R (2*E + 4128*exp (-(b*m/4))) f g := by
  intro o φ d unit
  let v (i : Slice.Free l N) : ℝ := if o = i then 1 else 0
  have seminorm : Gibbs.Lip R (fun x => φ (x o)) v := by
    intro x _ i y _
    by_cases r : o = i
    · subst i
      simpa [v,Real.dist_eq] using d.dist_le_mul y (x o)
    simp [v,r]
  have c : Conditioning.cost ((a.geometry l height).cell o p) v = 1 := by
    simp [Conditioning.cost,v,Conditioning.Cover.cell,Double.geometry]
  have w := z o _ v (d.continuous.comp (continuous_apply o))
    (fun x h => unit _ (by simpa using h o)) (fun i => by unfold v; split <;> norm_num) seminorm
  rw [c,mul_one] at w
  exact w

end Repeated

end
end YMCS.Torus.Vacuum.Forest
