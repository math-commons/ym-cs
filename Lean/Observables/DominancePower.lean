import FrozenSteps

/-!
# Antitonicity in the unused length of a positive strip insertion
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

lemma path_zero (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (r n : ℕ) :
    Freeze.path V A (n+1) 0 / (Cutoff.raw V 0)^(2*(r+1)+n+1) =
      ∑ i ∈ modes V, unitWeight (Cutoff.raw V) i.1^(n+1) *
        (‖Cutoff.block V A (i.2,i.1)‖^2 / Cutoff.raw V 0^(2*(r+1))) := by
  rw [path_eq,Finset.sum_div,add_assoc]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_zero,one_mul,coefficient,unitWeight,div_pow,pow_add (Cutoff.raw V 0)
    (2*(r+1)),mul_comm (Cutoff.raw V 0 ^ (2*(r+1))),div_mul_div_comm]

lemma sequence_anti (Y : ℕ → Cutoff.Panel) (W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r j : ℕ) (c : Fin m → ℂ) (h : n ≤ t) :
    sequence Y W₁ r t 0 j c ≤ sequence Y W₁ r n 0 j c := by
  simp only [Freeze.sequence,path_zero]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (div_nonneg (raw_nn ..) (raw_nn ..))
      (div_le_one_of_le₀ (ordered _ (Nat.zero_le _)) (raw_nn ..)) (Nat.succ_le_succ h))
    (div_nonneg (sq_nonneg _) (pow_nonneg (raw_nn ..) _))

lemma scaled_anti (v : 0 ≤ β) (l a b : ℕ) (z : ∀ i, Local r 2 (L₀ i))
    (u : ∀ i, Continuous (L₀ i)) (c : Fin m → ℂ) (h : n ≤ t) :
    scaled β l a b r t L₀ 0 c ≤ scaled β l a b r n L₀ 0 c := by
  obtain ⟨Y,W₁,w⟩ := represent v l a b z u
  exact le_of_tendsto_of_tendsto (w.limit t 0 c) (w.limit n 0 c)
    (.of_forall fun j => sequence_anti Y W₁ _ j c h)

#print axioms path_zero
#print axioms sequence_anti
#print axioms scaled_anti

end YMCS.Marked.Corner.Dominance
