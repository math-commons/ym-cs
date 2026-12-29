import LogSeries
import Mathlib.Data.Finsupp.Encodable

/-!
One ordinary scalar variable for every distinct label of the exponent.
The result is a single absolutely summable family on all occurrence
multisets, evaluating to the logarithm on the entire closed polydisk.
-/

namespace YMCS.Occurrence
open AbsoluteSeries Evaluation Vertices CountableRows LogSeries MeasureTheory Finset

noncomputable section
variable {α : Type*}

def power (u : α → ℂ) (m : α →₀ ℕ) : ℂ := m.prod fun i n => (u i)^n

def character (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) : Value (α →₀ ℕ) where
  atM := power u
  le m := by
    refine (Finset.norm_prod_le m.support (fun i => u i ^ m i)).trans (prod_le_one (fun _ _ => norm_nonneg _) ?_)
    intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu i)
  zero := by simp [power]
  prod i j := Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

theorem point (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (a : α) :
    (character u hu).atM (Finsupp.single a 1) = u a := by
  change (Finsupp.single a (1:ℕ)).prod (fun i n => (u i)^n) = _
  rw [Finsupp.prod_single_index (by simp),pow_one]

variable {ι E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] (V : Input ι α E ℂ) (P : Parameters)

def label : Input ι α E (A (α →₀ ℕ)) where
  S := V.S
  p := V.p
  pos := V.pos
  d := V.d
  extra := V.extra
  loc := V.loc
  incl := V.incl
  coord := V.coord
  meas := V.meas
  odd := V.odd
  unit := V.unit
  coeff a := atom (Finsupp.single a 1) (V.coeff a)

omit [Fintype ι] in
theorem retain (row : Row V P) : Row (label V) P := by
  intro F i
  simpa only [Input.charge,label,norm_atom] using row F i

omit [Fintype ι] [LinearOrder ι] in
theorem term (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (X : ι → E) (a : α) :
    test (character u hu) ((label V).term P X a) = u a * V.term P X a := by
  simp only [Input.term,label,map_smul,basis_eval,point,mul_smul_comm]
  rfl

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def actual (B : Finset ι) (u : α → ℂ) :=
  ∫ X, Complex.exp (∑' a, if V.S a ⊆ B then u a * V.term P X a else 0)
    ∂Conditioned.product μ (P.δ/P.t)

def coeff (B : Finset ι) (x : ι) (m : α →₀ ℕ) :=
  entry m (logAt (label V) P μ B x)

theorem coefficients (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B) :
    let c := coeff V P μ B x
    Summable (fun m => ‖c m‖) ∧ (∑' m, ‖c m‖) ≤ (P.t/P.u)^2 ∧
    ∀ u : α → ℂ, (∀ a, ‖u a‖ ≤ 1) →
      actual V P μ B u ≠ 0 ∧ actual V P μ (B.erase x) u ≠ 0 ∧
      HasSum (fun m => power u m * c m)
        (Complex.log (actual V P μ B u / actual V P μ (B.erase x) u)) := by
  obtain ⟨s,b,h⟩ := rooted (label V) P μ dim (retain V P row) slack hx
  refine ⟨s,b,?_⟩
  intro u hu
  have eval (D : Finset ι) :
      observed (label V) P μ (character u hu) D = actual V P μ D u := by
    simp only [observed,term,actual]
    rfl
  have get := h (character u hu)
  rw [eval,eval] at get
  exact get

end
end YMCS.Occurrence
