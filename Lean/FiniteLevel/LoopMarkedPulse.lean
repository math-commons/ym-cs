import LoopMarkedSpin

/-!
# Single-column tests for the initial color derivative
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open scoped ComplexConjugate
open Matrix Prediction

def pulse (i : ι) (a : Axis) : ι → T :=
  fun j => if i=j then unit a else 0

def act (g : SU) (X : ι → T) : ι → T := fun i => Colour.adjoint g (X i)

lemma decompose (x : T) : x = ∑ a, x a • unit a := by
  ext b
  simp [unit]

lemma halfturn_coord (a b : Axis) (x : T) :
    Colour.adjoint (halfturn a) x b = if b=a then x b else -(x b) := by
  conv_lhs => rw [decompose x,map_sum]
  simp only [map_smul,turn_generator ]
  simp
  rw [sum_eq_single b]
  · split <;> simp_all [unit]
  · intro c _ h
    split <;> simp [unit,h]
  · simp

omit [Fintype ι] in
lemma halfturn_fixed (i : ι) (a : Axis) : act (halfturn a) (pulse i a) = pulse i a := by
  funext j
  by_cases h : i = j <;> simp [act,pulse,h,turn_generator]

omit [Fintype ι] in
lemma wheel_next (i : ι) (a : Axis) : act wheel (pulse i a) = pulse i (a+1) := by
  funext j
  by_cases h : i = j <;> simp [act,pulse,h,cycle_generator]

lemma form_pulse (W : ι × Axis → ℝ) (i : ι) (a : Axis) : form W (pulse i a) = W (i,a) := by
  unfold form
  rw [sum_eq_single (i,a)]
  · simp [pulse,unit]
  · rintro ⟨j,b⟩ _ h
    by_cases e : i = j
    · subst j
      simp at h
      simp [pulse,unit,Ne.symm h]
    simp [pulse,e]
  · simp

lemma angle_pulse (W : Rows ι) (i : ι) (a b : Axis) :
    angle W (pulse i a) b = W b (i,a) := form_pulse _ _ _

#print axioms decompose
#print axioms halfturn_coord
#print axioms halfturn_fixed
#print axioms wheel_next
#print axioms form_pulse
#print axioms angle_pulse
end YMCS.Torus.WilsonLoop.Marked.Ball

