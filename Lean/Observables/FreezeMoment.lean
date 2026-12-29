import FreezeBlock

/-!
# Double spectral moments for simultaneous increases in both separations
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

def path (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n s : ℕ) :=
  (reflected V A (n+s) s).re / (Cutoff.raw V 0)^(2*s)

def modes (V : Cutoff.Panel) :=
  range (Fintype.card V.J) ×ˢ range (Fintype.card V.J)

def coefficient (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n : ℕ) (i : ℕ × ℕ) :=
  Cutoff.raw V i.1 ^ n * ‖Cutoff.block V A (i.2,i.1)‖^2

def ratio (X : ℕ → ℝ) (i : ℕ × ℕ) := unitWeight X i.1 * unitWeight X i.2

lemma coefficient_nn (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n : ℕ) (i : ℕ × ℕ) :
    0 ≤ coefficient V A n i := mul_nonneg (pow_nonneg (raw_nn ..) n) (sq_nonneg _)

lemma path_eq (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n s : ℕ) :
    path V A n s = ∑ i ∈ modes V,
      ratio (Cutoff.raw V) i ^ s * coefficient V A n i := by
  rw [path,range_trace,tsum_eq_sum (s:=modes V),Finset.sum_div]
  · refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
    simp only [ratio,unitWeight,coefficient,pow_add,mul_pow,div_pow,pow_mul,sq]
    ring
  rintro ⟨i,j⟩ e
  simp only [modes,mem_product,mem_range,not_and] at e
  by_cases b : i < Fintype.card V.J
  · simp [Cutoff.block,show ¬ j < Fintype.card V.J from e b]
  simp [Cutoff.block,b]

lemma path_nn (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n s : ℕ) :
    0 ≤ path V A n s := by
  rw [path_eq]
  exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg
    (mul_nonneg (div_nonneg (raw_nn ..) (raw_nn ..)) (div_nonneg (raw_nn ..) (raw_nn ..))) _)
    (coefficient_nn ..)

lemma path_bound (n : ℕ)
    (b : ∀ i j, Cutoff.block V A (j,i) ≠ 0 →
      ratio (Cutoff.raw V) (i,j)^s ≤ C₁ * ratio (Cutoff.raw V) (i,j)^t + C₂) :
    path V A n s ≤ C₁ * path V A n t + C₂ * path V A n 0 := by
  simp only [path_eq,pow_zero,one_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun ⟨i,j⟩ _ => ?_
  by_cases h : Cutoff.block V A (j,i) = 0
  · simp [coefficient,h]
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (b i j h) (coefficient_nn ..)

#print axioms coefficient_nn
#print axioms path_eq
#print axioms path_nn
#print axioms path_bound

end YMCS.Marked.Corner.Freeze
