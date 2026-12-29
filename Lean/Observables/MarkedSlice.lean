import CrossoverMoving

/-!
# Compress a positive weighted sum of powers to the first transfer modes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Dominance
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

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

open Freeze
open Five.Exterior.Counts (RangeCost stretch distanceRate excessAt toll slope diag)
variable {M E : ℝ} {t₂ : ℕ}

open Five.Exterior.Counts (excess_line excess_rotate stretch_pos toll_nn toll_succ toll_zero)
variable {J₀ : ℕ}

open Five.Exterior.Counts (discarded split_heat retained_range size_hi)

open Clover (mirrorSite pointwise)

variable {j₀ s₀ s₁ t₀' : ℕ}

variable {c₂ : Fin k₀ → ℝ}

omit [Fintype I]

def sliceMass (S : Finset I) (idx : I → ℕ) (a : I → ℝ) (j : ℕ) :=
  ∑ i ∈ S, if idx i = j then a i else 0

def sampleSum (c : Fin k₀ → ℝ) (X : ℕ → ℝ) (n : ℕ) := ∑ j, c j * (X j)^n

lemma compress (S : Finset I) (idx : I → ℕ) (a : I → ℝ) (X : ℕ → ℝ) (d n : ℕ) :
    sampleSum (fun j : Fin d => sliceMass S idx a j) X n =
      ∑ i ∈ S, if idx i < d then a i * X (idx i) ^ n else 0 := by
  rw [sampleSum,Fin.sum_univ_eq_sum_range (fun j => sliceMass S idx a j * X j ^ n)]
  simp only [sliceMass,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [sum_ite_eq,mem_range]

lemma compress_bound (S : Finset I) (idx : I → ℕ) (a : I → ℝ) (X : ℕ → ℝ)
    (b : ∀ i, 0 ≤ a i) (p : ∀ j, 0 ≤ X j) (q : Antitone X) (d n : ℕ) :
    ∑ i ∈ S, a i * X (idx i) ^ n -
      sampleSum (fun j : Fin d => sliceMass S idx a j) X n ∈
      Set.Icc (0:ℝ) ((∑ i ∈ S, a i)*X d ^ n) := by
  rw [compress,← Finset.sum_sub_distrib,Finset.sum_mul]
  constructor
  · apply sum_nonneg
    intro i _
    split
    · exact sub_nonneg.mpr le_rfl
    rw [sub_zero]
    exact mul_nonneg (b i) (pow_nonneg (p _) _)
  apply sum_le_sum
  intro i _
  split
  · rw [sub_self]
    exact mul_nonneg (b i) (pow_nonneg (p _) _)
  · next e =>
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p _) (q (le_of_not_gt e)) _) (b i)

lemma slice_range (S : Finset I) (idx : I → ℕ) (a : I → ℝ)
    (b : ∀ i, 0 ≤ a i) (j : ℕ) : sliceMass S idx a j ∈ Set.Icc (0:ℝ) (∑ i ∈ S, a i) := by
  exact ⟨sum_nonneg fun i _ => by split <;> [exact b i; exact le_rfl],
    sum_le_sum fun i _ => by split <;> [exact le_rfl; exact b i]⟩

#print axioms compress
#print axioms compress_bound
#print axioms slice_range

end YMCS.Marked.Corner.Dominance
