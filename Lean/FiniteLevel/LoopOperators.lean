import LoopCompact
/-!
# Commuting equal-time Wilson operators in the limiting Hilbert representation
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}


namespace Joint
variable (P : ProbabilityMeasure TraceBox)

abbrev Space := Lp ℂ 2 (P : Measure TraceBox)

def base : Space P := Lp.const 2 (P : Measure TraceBox) (1:ℂ)

lemma base_unit : ‖base P‖ = 1 := by
  rw [base,Lp.norm_const _ _ _ (by norm_num)]
  simp [Measure.real]

lemma base_ae : ∀ᵐ v ∂(P : Measure TraceBox), base P v = 1 :=
  Lp.coeFn_const 2 (P : Measure TraceBox) (1:ℂ)

def coordinate (i : ℕ) : Insertion TraceBox where
  eval := observe i
  meas := (observe_cont i).measurable
  real := by intro v; simp [observe]
  bound := by
    intro v
    rw [observe,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (v i).property

def operator (i : ℕ) : Space P →L[ℂ] Space P :=
  (coordinate i).operator ℂ (P : Measure TraceBox)

theorem apply_ae (i : ℕ) (f : Space P) :
    ∀ᵐ v ∂(P : Measure TraceBox), operator P i f v = observe i v * f v :=
  (coordinate i).apply_ae ℂ _ f

theorem valid (i : ℕ) : ‖operator P i‖ ≤ 1 ∧ IsSelfAdjoint (operator P i) ∧
    ∀ j, Commute (operator P i) (operator P j) :=
  ⟨(coordinate i).norm_le ℂ _,(coordinate i).selfadjoint ℂ _,
    fun j => (coordinate i).commute ℂ (coordinate j) _⟩

def word (I : List ℕ) := (I.map (operator P)).prod

lemma word_ae (I : List ℕ) : ∀ᵐ v ∂(P : Measure TraceBox),
    word P I (base P) v = (I.map (fun i => observe i v)).prod := by
  induction I with
  | nil => simpa only [word,List.map_nil,List.prod_nil,one_apply_eq_self]
      using base_ae P
  | cons i I ih =>
    have j : word P (i :: I) = operator P i * word P I := by simp [word]
    rw [j,mul_apply_eq_comp]
    filter_upwards [ih,apply_ae P i (word P I (base P))] with v a b
    rw [b,a,List.map_cons,List.prod_cons]

theorem read {m : ℕ} (i : Fin m → ℕ) :
    inner ℂ (base P) (word P (List.ofFn i) (base P)) =
      ∫ v, ∏ j, observe (i j) v ∂(P : Measure TraceBox) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [word_ae P (List.ofFn i),base_ae P] with v a b
  rw [b,a,RCLike.inner_apply,map_one,mul_one,List.map_ofFn,List.prod_ofFn]
  rfl

end Joint

theorem Converges.operator_limit (t : Converges β l C φ P) {m : ℕ} (i : Fin m → ℕ) :
    Tendsto (fun j => correlator (β (φ j)) l (fun k => (C (φ j) (i k)).toContour)) atTop
      (𝓝 (inner ℂ (Joint.base P) (Joint.word P (List.ofFn i) (Joint.base P)))) := by
  rw [Joint.read]
  exact t.moments i

#print axioms Joint.base_unit
#print axioms Joint.base_ae
#print axioms Joint.apply_ae
#print axioms Joint.valid
#print axioms Joint.word_ae
#print axioms Joint.read
#print axioms Converges.operator_limit

end YMCS.Torus.WilsonLoop
