import ParityPolarState
/-!
# The new Gaussian covariance and cumulant at a cut
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
namespace ResponseState
variable (m : ResponseState E) (K : Stage E F)
    (k : Option (Fin 2)) (L : F →L[ℝ] E) (R : Z →L[ℝ] E)

def mixedField (k : Option (Fin 2)) : E → ℝ :=
  match k with
  | some i => if i = 0 then m.HX else m.HY
  | none => m.HXY

def coupled (k : Option (Fin 2)) (u : F) : ℝ :=
  match k with
  | some i => K.pair m.H (if i = 0 then m.X else m.Y) u
  | none => K.triple m.H m.X m.Y u + K.pair m.H m.XY u +
      K.pair m.X m.HY u + K.pair m.Y m.HX u

theorem mean_split (u : F) :
    (m.advance K).mixedField k u - (m.advance K).mixedField k 0 =
      (K.mean (m.mixedField k) u - K.mean (m.mixedField k) 0) +
      (m.coupled K k u - m.coupled K k 0) := by
  cases k with
  | some i =>
    fin_cases i <;> simp [mixedField,coupled,advance] <;> ring
  | none =>
    simp only [mixedField,coupled,advance,raw,response,Stage.mean,Stage.triple,Stage.pair]
    ring

theorem mixed_gaussian (e : m.Quadratic) (u : F) :
    let K := Stage.gaussian L R
    (m.advance K).mixedField k u - (m.advance K).mixedField k 0 =
      (m.mixedField k (L u) - m.mixedField k 0) +
      (m.coupled K k u - m.coupled K k 0) := by
  have d : Poly (m.mixedField k) ∧ QuadraticPart (m.mixedField k) := by
    cases k with
    | some i =>
      fin_cases i
      · exact ⟨m.hx,e.hx⟩
      exact ⟨m.hy,e.hy⟩
    | none => exact ⟨m.hxy,e.hxy⟩
  dsimp only
  rw [mean_split,quadratic_mean L R d.1 d.2]

#print axioms mean_split
#print axioms mixed_gaussian
end ResponseState
end YMCS.Curvature.Block.Matching
end
