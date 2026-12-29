import CrossoverVolume

/-!
# Real powers of a limiting spectrum are independent of transfer direction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

def curve (A : Fin d → ℝ≥0) (z : ℝ) : ℝ := ∑ j, (A j:ℝ)^z

def evaluate (z : ℝ) : ℝ≥0 →* ℝ :=
  ⟨⟨fun x => (x:ℝ)^z,one_rpow _⟩,fun x y => mul_rpow x.prop y.prop⟩

lemma eval_curve (A : Fin d → ℝ≥0) (z : ℝ) :
    MonoidAlgebra.lift ℤ ℝ ℝ≥0 (evaluate z) (elements ℤ A) = curve A z := by
  rw [elements,map_sum,curve]
  exact sum_congr rfl fun j _ => MonoidAlgebra.lift_of (evaluate z) _

lemma curve_heat (A : Fin d → ℝ≥0) (n : ℕ) : curve A n = heat A n := by
  simp [curve,heat]

lemma curve_unique (b : ∀ n, 0 < n → heat A n = heat B n) : curve A = curve B := by
  have e : elements ℤ A = elements ℤ B := sub_eq_zero.mp (detect (tendsto_add_atTop_nat 1)
    (by rw [map_sub,read_elements,read_elements,heat_zero,heat_zero,sub_self])
    (fun n => by rw [map_sub,read_elements,read_elements,b _ (by omega),sub_self]))
  funext z
  rw [← eval_curve,← eval_curve,e]

def powerList (A : Fin d → ℝ≥0) (z : ℝ) (j : Fin d) : ℝ≥0 :=
  ⟨(A j:ℝ)^z,rpow_nonneg (A j).prop z⟩

lemma curve_scale (A : Fin d → ℝ≥0) (f z : ℝ) :
    curve (powerList A f) z = curve A (f*z) := by
  unfold curve
  exact sum_congr rfl fun j _ => (Real.rpow_mul (A j).prop f z).symm

#print axioms eval_curve
#print axioms curve_heat
#print axioms curve_unique
#print axioms curve_scale

end YMCS.Five.Exterior.Counts.Crossover
