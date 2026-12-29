import MarkedSlice

/-!
# One coefficient vector represents all longer reflected strips at a common gate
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

def markMass (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (r n : ℕ) (i : ℕ × ℕ) :=
  unitWeight (Cutoff.raw V) i.1^(n+1) *
    (‖Cutoff.block V A (i.2,i.1)‖^2 / Cutoff.raw V 0^(2*(r+1)))

lemma markMass_nn (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (r n : ℕ) (i : ℕ × ℕ) :
    0 ≤ markMass V A r n i :=
  mul_nonneg (pow_nonneg (div_nonneg (raw_nn ..) (raw_nn ..)) _)
    (div_nonneg (sq_nonneg _) (pow_nonneg (raw_nn ..) _))

lemma sequence_long (Y : ℕ → Cutoff.Panel) (W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r n t j : ℕ) (c : Fin m → ℂ) :
    sequence Y W₁ r (n+t) 0 j c =
      ∑ i ∈ modes (Y j), markMass (Y j) (Padding.combine (W₁ j) c) r n i *
        unitWeight (Cutoff.raw (Y j)) i.1 ^ t := by
  rw [Freeze.sequence,path_zero]
  apply sum_congr rfl
  intro i _
  rw [markMass,show n+t+1 = n+1+t by omega,pow_add]
  ring

lemma sequence_origin (Y : ℕ → Cutoff.Panel) (W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r n j : ℕ) (c : Fin m → ℂ) :
    sequence Y W₁ r n 0 j c =
      ∑ i ∈ modes (Y j), markMass (Y j) (Padding.combine (W₁ j) c) r n i :=
  path_zero ..

def Approximates (d : ℕ) (X u : ℕ → ℝ) (v : Fin d → ℝ) : Prop :=
  (∀ i, v i ∈ Set.Icc (0:ℝ) (u 0)) ∧
    ∀ t, u t - sampleSum v X t ∈ Set.Icc (0:ℝ) (u 0 * X d ^ t)

lemma panel_list (Y : ℕ → Cutoff.Panel) (W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r n j d : ℕ) (c : Fin m → ℂ) :
    ∃ v, Approximates d (unitWeight (Cutoff.raw (Y j)))
      (fun t => sequence Y W₁ r (n+t) 0 j c) v := by
  let a := markMass (Y j) (Padding.combine (W₁ j) c) r n
  refine ⟨fun i => sliceMass (modes (Y j)) Prod.fst a i,?_,?_⟩
  · intro i
    simp only [Nat.add_zero,sequence_origin]
    exact slice_range _ _ _ (markMass_nn _ _ _ _) i
  intro t
  simp only [Nat.add_zero]
  rw [sequence_long,sequence_origin]
  exact compress_bound _ _ a _ (markMass_nn _ _ _ _)
    (fun _ => div_nonneg (raw_nn ..) (raw_nn ..))
    (fun _ _ h => div_le_div_of_nonneg_right (ordered _ h) (raw_nn ..)) d t

#print axioms markMass_nn
#print axioms sequence_long
#print axioms sequence_origin
#print axioms panel_list

end YMCS.Marked.Corner.Dominance
