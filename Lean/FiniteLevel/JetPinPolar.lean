import JetFullBox
/-!
# Polarization on pairs of unit coordinate pulses

The sum and difference are each halved, so the measurements stay
inside the unit box even at coincident indices.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type}

abbrev Pin (ι : Type) := ι × Axis

def readPin (X : ι → Colour.Triple) (i : Pin ι) : ℝ := X i.1 i.2

def spoke (i : Pin ι) (x : ι) : Colour.Triple :=
  if x = i.1 then EuclideanSpace.single i.2 1 else 0

def probeAt (i j : Pin ι) (r : ℝ) := (1/2:ℝ) • (spoke i + r • spoke j)

lemma spoke_read (i j : Pin ι) : readPin (spoke i) j = if j = i then 1 else 0 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases x : j = i <;> by_cases y : b = a <;>
    simp [readPin,spoke,x,y,Ne.symm]

lemma probe_read (i j b : Pin ι) (r : ℝ) :
    readPin (probeAt i j r) b =
    ((if b = i then 1 else 0) + r * (if b = j then 1 else 0))/2 := by
  rw [← spoke_read i,← spoke_read j]
  simp [readPin,probeAt]
  ring

lemma probe_pulse (i j : Pin ι) {r : ℝ} (h : |r| ≤ 1) :
    pulse {i.1,j.1} (probeAt i j r) := by
  have one (a : Pin ι) (x : ι) : ‖spoke a x‖ ≤ 1 := by
    rw [spoke]
    split <;> simp
  constructor
  · intro x
    rw [probeAt,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have b := mul_le_one₀ h (norm_nonneg _) (one j x)
    linarith [one i x,show |(1/2:ℝ)| = 1/2 by norm_num]
  intro x hx
  simp only [mem_insert,mem_singleton,not_or] at hx
  simp [probeAt,spoke,hx]

variable [Fintype ι]

def reconstruct (H : (ι → Colour.Triple) → ℂ) (X : ι → Colour.Triple) :=
  ∑ i : Pin ι, ∑ j : Pin ι, (readPin X i:ℂ) * (readPin X j:ℂ) *
    (H (probeAt i j 1) - H (probeAt i j (-1)))

lemma product_polar (X : ι → Colour.Triple) (a b : Pin ι) (w : ℂ) :
    reconstruct (fun Y => (readPin Y a:ℂ) * (readPin Y b:ℂ) * w) X =
      (readPin X a:ℂ) * (readPin X b:ℂ) * w := by
  have pair (i j : Pin ι) :
      (readPin (probeAt i j 1) a:ℂ) * (readPin (probeAt i j 1) b:ℂ) * w -
      (readPin (probeAt i j (-1)) a:ℂ) * (readPin (probeAt i j (-1)) b:ℂ) * w =
      (if a = i then if b = j then w / 2 else 0 else 0) +
      (if b = i then if a = j then w / 2 else 0 else 0) := by
    simp only [probe_read]
    split_ifs <;> push_cast <;> ring
  simp only [reconstruct,pair,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,
    mem_univ,ite_true,sum_ite_irrel,sum_const_zero]
  ring

#print axioms product_polar
end YMCS.Curvature.Jet.Sparse
end
