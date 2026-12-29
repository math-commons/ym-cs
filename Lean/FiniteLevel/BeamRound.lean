import BeamBalance
/-!
# Ordinary lattice rounding implements every fixed positive physical time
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable {m : ℕ → ℕ} {a : ℕ → ℝ} (B : ∀ i, Cube (m i))

def date (n : ℕ) (a t : ℝ) : Aux.T n :=
  ⟨min n ⌊t/a⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma steps {a t : ℝ} {n : ℕ} (p : 0 < a) (h : 0 < t) (v : t ≤ a*n) :
    t-a ≤ a*(date n a t).val ∧ a*(date n a t).val ≤ t := by
  have d : ⌊t/a⌋₊ ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (div_pos h p).le).trans ((div_le_iff₀' p).mpr v))
  rw [date,Fin.val_mk,min_eq_right d]
  have y := (div_lt_iff₀' p).mp (Nat.lt_floor_add_one (t/a))
  exact ⟨by linarith, (le_div_iff₀' p).mp (Nat.floor_le (div_pos h p).le)⟩

lemma rounded (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {t : ℝ} (p : 0 < t) :
    Tendsto (fun i => a i * (date (m i) (a i) t).val) atTop (𝓝 t) := by
  have k := (tendsto_const_nhds (x:=t)).sub u
  rw [sub_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' k tendsto_const_nhds ?_ ?_
  · filter_upwards [w.eventually (eventually_ge_atTop t)] with i v
    exact (steps (b i) p v).1
  filter_upwards [w.eventually (eventually_ge_atTop t)] with i v
  exact (steps (b i) p v).2

theorem Joint.rounded_limit {φ : ℕ → ℕ} {ν : Label → FiniteMeasure Band}
    (z : Joint B a φ ν) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) (y) {t : ℝ} (p : 0 < t) :
    Tendsto (fun i => ((B (φ i)).pick y).arc (date (m (φ i)) (a (φ i)) t))
      atTop (𝓝 (heat (ν y) t)) :=
  z.at_date y t p _ ((rounded b u w p).comp z.increasing.tendsto_atTop)

#print axioms rounded
#print axioms Joint.rounded_limit

end Beam
end YMCS.Torus.WilsonLoop.Time
