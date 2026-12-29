import MeanStable
/-!
# Joint trace laws supported on the diagonal by coordinate mean-square agreement
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {W : ℕ → Shape} {b : ℕ → ℝ}
variable {C D : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

def weave (A B : ℕ → Spatial N) (j : ℕ) :=
  if j%2 = 0 then A (j/2) else B (j/2)

def first (v : TraceBox) : TraceBox := fun i => v (2*i)
def second (v : TraceBox) : TraceBox := fun i => v (2*i+1)

lemma left (A B : ℕ → Spatial N) (U : Field N) :
    first (profile (weave A B) U) = profile A U := by
  funext i
  apply Subtype.ext
  simp [first,profile,weave]

lemma right (A B : ℕ → Spatial N) (U : Field N) :
    second (profile (weave A B) U) = profile B U := by
  funext i
  apply Subtype.ext
  simp [second,profile,weave,show (2*i+1)/2 = i by omega]

def matchSq (b : ℕ → ℝ) (l : ℕ) (C D : ∀ j, ℕ → Spatial (W j)) :=
  ∀ i, Tendsto (fun j => expectation (b j) l
    (fun U => (↑(‖(D j i).value U - (C j i).value U‖^2) : ℂ))) atTop (𝓝 0)

theorem diagonal (h : matchSq b l C D)
    (q : Converges b l (fun j => weave (C j) (D j)) φ P) :
    ∀ᵐ v ∂(P : Measure TraceBox), first v = second v := by
  suffices ∀ᵐ v ∂(P : Measure TraceBox), ∀ i, first v i = second v i from
    this.mono fun _ hv => funext hv
  rw [ae_all_iff]
  intro i
  let f (v : TraceBox) := ‖observe i (second v) - observe i (first v)‖^2
  have cf : Continuous f :=
    ((observe_cont (2*i+1)).sub (observe_cont (2*i))).norm.pow 2
  have a := q.2 (fun v => (f v:ℂ)) (Complex.continuous_ofReal.comp cf)
  simp only [f,left,right,observe_value] at a
  have z := tendsto_nhds_unique a ((h i).comp q.1.tendsto_atTop)
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at z
  have eq := (integral_eq_zero_iff_of_nonneg (f:=f) (fun _ => sq_nonneg _)
    (cf.integrable_of_hasCompactSupport (.of_compactSpace _))).mp z
  filter_upwards [eq] with v ev
  exact Subtype.ext (Complex.ofReal_injective
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ev))).symm)

#print axioms left
#print axioms right
#print axioms diagonal

end YMCS.Torus.WilsonLoop.Average
