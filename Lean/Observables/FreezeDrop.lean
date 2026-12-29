import FreezeEscape

/-!
# The retained deficit and one omitted eigenvalue bound all later losses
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

def penalty (X : ℕ → ℝ) (r s t : ℕ) :=
  1 - unitWeight X r ^ (2*t) + unitWeight X (r+1) ^ s

lemma split_ratio (V : Cutoff.Panel) (i j r : ℕ) :
    unitWeight (Cutoff.raw V) r ^ 2 ≤ ratio (Cutoff.raw V) (i,j) ∨
    ratio (Cutoff.raw V) (i,j) ≤ unitWeight (Cutoff.raw V) (r+1) := by
  have ant : Antitone (unitWeight (Cutoff.raw V)) :=
    fun _ _ a => div_le_div_of_nonneg_right (ordered V a) (raw_nn V 0)
  by_cases a : i ≤ r
  · by_cases b : j ≤ r
    · rw [sq]
      exact Or.inl (mul_le_mul (ant a) (ant b) (unit_range V _).1 (unit_range V _).1)
    exact Or.inr ((mul_le_of_le_one_left (unit_range V j).1
      (unit_range V i).2).trans (ant (by omega)))
  exact Or.inr ((mul_le_of_le_one_right (unit_range V i).1
    (unit_range V j).2).trans (ant (by omega)))

lemma price_ratio (V : Cutoff.Panel) (i j r s t : ℕ) :
    ratio (Cutoff.raw V) (i,j) ^ s ≤
      ratio (Cutoff.raw V) (i,j) ^ t + penalty (Cutoff.raw V) r s t := by
  have y := ratio_range V (i,j)
  have p := pow_nonneg (unit_range V (r+1)).1 s
  unfold penalty
  rw [pow_mul]
  rcases split_ratio V i j r with a|a
  · linarith only [pow_le_pow_left₀ (sq_nonneg _) a t, pow_le_one₀ y.1 y.2 (n:=s),p]
  have b := unit_range V r
  linarith only [pow_le_pow_left₀ y.1 a s,pow_nonneg y.1 t,
    pow_le_one₀ (sq_nonneg _) (pow_le_one₀ b.1 b.2) (n:=t)]

lemma price_path (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n r s t : ℕ) :
    path V A n s ≤ path V A n t + penalty (Cutoff.raw V) r s t * path V A n 0 := by
  have b := path_bound (V:=V) (A:=A) (s:=s) (t:=t) (C₁:=1)
    (C₂:=penalty (Cutoff.raw V) r s t) n (fun i j _ => by
      rw [one_mul];exact price_ratio ..)
  simpa using b

#print axioms split_ratio
#print axioms price_ratio
#print axioms price_path

end YMCS.Marked.Corner.Freeze
