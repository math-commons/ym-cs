import LoopTimeRankSharp
/-!
# Open staples for a strip of width one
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

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

def staple (i j : Axis) (U : Field N) (x : Site N) : ℕ → SU
  | 0 => U (x,j)
  | n+1 => U (x,i) * staple i j U (Torus.step x i) n * (U (Torus.step x j,i))⁻¹

def trace (g : SU) := Matrix.trace g.val / 2
def closed (i j : Axis) (x : Site N) (n : ℕ) (U : Field N) :=
  trace (staple i j U x n * (U (x,j))⁻¹)
def row (β : ℝ) (l : ℕ) (i j : Axis) (N : Shape) (n : ℕ) :=
  (expectation β l (closed i j (0:Site N) n)).re

lemma staple_cont (i j : Axis) (x : Site N) (n : ℕ) :
    Continuous (fun U => staple i j U x n) := by
  induction n generalizing x with
  | zero => exact continuous_apply _
  | succ n h =>
    simp only [staple]
    exact ((continuous_apply _).mul (h _)).mul (continuous_apply _).inv

lemma closed_cont (i j : Axis) (x : Site N) (n : ℕ) : Continuous (closed i j x n) :=
  ((staple_cont i j x n).mul (continuous_apply _).inv).subtype_val.matrix_trace.div_const _

lemma bound (g : SU) : ‖trace g‖ ≤ 1 := by
  rw [trace,norm_div,trace_fin_two]
  have e : ‖(2:ℂ)‖ = 2 := by simp
  rw [e,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  linarith only [entry_le g.property 0 0,entry_le g.property 1 1]

lemma slide (i j : Axis) (x v : Site N) (n : ℕ) (U : Field N) :
    staple i j (Rigid.slide v U) x n = staple i j U (Rigid.addr v x) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n h =>
    rw [staple,h,staple,Rigid.addr_step]
    simp only [Rigid.slide,Rigid.addr_step]

lemma start (β : ℝ) (l : ℕ) (i j : Axis) (x : Site N) (n : ℕ) :
    (expectation β l (closed i j x n)).re = row β l i j N n := by
  have a : Integrable (fun U => density β l U * closed i j (0:Site N) n U) (prior N) :=
    ((density_continuous β l).mul (closed_cont _ _ _ _)).integrable_of_hasCompactSupport
      (μ:=prior N) (.of_compactSpace _)
  unfold row expectation
  conv_rhs => rw [← Momentum.rearranged (Rigid.slide_law x) a]
  have r : Rigid.addr x 0 = x := zero_add _
  simp only [invariant_density,closed,slide,r]
  unfold Rigid.slide
  rw [r]

end Bar

#print axioms Bar.staple_cont
#print axioms Bar.closed_cont
#print axioms Bar.bound
#print axioms Bar.slide
#print axioms Bar.start

end YMCS.Torus.WilsonLoop.Time
