import ProbeRows
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PhysicalRows
open CountableRows Vertices Torus Torus.Vacuum
noncomputable section
variable {ι α : Type} [LinearOrder ι] [Fintype ι] {P Q : Parameters}
  {V : Input ι α Colour.Triple ℂ} {src : α → Bool} {q : ℝ}

theorem kept_base (p : Setup P Q q) (r : Row V P) (src : α → Bool)
    (X : ι → Colour.Triple) :
    SourceRows.part (insertSquare P V src) Q squareFlag false X =
    SourceRows.part V P src false X := by
  apply HasSum.tsum_eq
  nth_rw 1 [← add_zero (SourceRows.part V P src false X)]
  apply HasSum.sum
  · exact (subseries r src false X).congr_fun (fun a => unchanged p X a)
  · simp [squareFlag,Function.comp_def,hasSum_zero]

omit [LinearOrder ι] in
theorem inserted (p : Setup P Q q) (V : Input ι α Colour.Triple ℂ)
    (src : α → Bool) (X : ι → Colour.Triple) :
    SourceRows.part (insertSquare P V src) Q squareFlag true X =
      (square P X:ℂ) := by
  apply HasSum.tsum_eq
  nth_rw 1 [← zero_add (square P X:ℂ)]
  apply HasSum.sum
  · simp [squareFlag,Function.comp_def,hasSum_zero]
  · convert hasSum_fintype _ using 1
    rw [Fintype.sum_prod_type]
    simp only [Function.comp_apply,squareFlag,Sum.isRight_inr,if_true,one_added p X,
      square,EuclideanSpace.norm_sq_eq,mul_sum,Complex.ofReal_sum]

variable {G : (ι → Colour.Triple) → ℝ} {A : (ι → Colour.Triple) → ℂ}

/-- A universal source with no inherited coefficients. It is inserted
in the same unmarked law as the first three insertions. -/
def probe (p : Setup P Q q) (a : SourceRows.Expansion ι Colour.Triple P G A q) :
    SourceRows.Expansion ι Colour.Triple Q G (fun X => (square P X:ℂ)) q where
  α := a.α ⊕ ι × Axis
  num := by letI := a.num; infer_instance
  V := insertSquare P a.V a.src
  src := squareFlag
  good := inserted_test p a.good.row _
  common X := (kept_base p a.good.row a.src X).trans (a.common X)
  source := inserted p a.V a.src

end
end YMCS.PhysicalRows
