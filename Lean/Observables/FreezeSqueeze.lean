import FreezeMacroscopic

/-!
# The moving-separation squeeze with unequal outer and inner limits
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

lemma barriers {F : ι → ℝ} {A B : ℕ → ι → ℝ} {a b : ℕ → ℝ} {u : ℝ}
    (lo : Tendsto a atTop (𝓝 u)) (hi : Tendsto b atTop (𝓝 u))
    (e : ∀ s, Tendsto (A s) φ (𝓝 (a s))) (p : ∀ s, Tendsto (B s) φ (𝓝 (b s)))
    (v : ∀ s, ∀ᶠ i in φ, A s i ≤ F i ∧ F i ≤ B s i) :
    Tendsto F φ (𝓝 u) := by
  apply tendsto_order.2
  constructor
  · intro x y
    obtain ⟨s,z⟩ := (lo.eventually (lt_mem_nhds y)).exists
    filter_upwards [(e s).eventually (lt_mem_nhds z),v s] with i a b
    exact lt_of_lt_of_le a b.1
  intro x y
  obtain ⟨s,z⟩ := (hi.eventually (gt_mem_nhds y)).exists
  filter_upwards [(p s).eventually (gt_mem_nhds z),v s] with i a b
  exact lt_of_le_of_lt b.2 a

lemma converge {F : ι → ℕ → ℝ} {A : ℕ → ℝ} {C : ι → ℝ} {u : ℝ}
    (w : Tendsto t₀ φ atTop) (p : q ∈ Set.Ico (0:ℝ) 1)
    (k : Tendsto C φ (𝓝 0)) (v : Tendsto A atTop (𝓝 u))
    (i : ∀ s, Tendsto (fun j => F j s) φ (𝓝 (A s)))
    (e : ∀ s, ∀ᶠ j in φ, s ≤ t₀ j →
      F j s ≤ F j (t₀ j) + (C j + q ^ s) * F j 0 ∧ F j (t₀ j) ≤ F j s) :
    Tendsto (fun j => F j (t₀ j)) φ (𝓝 u) := by
  have b := v.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one p.1 p.2).mul_const (A 0))
  rw [zero_mul,sub_zero] at b
  let B (s : ℕ) (j : ι) := F j s - (C j + q ^ s) * F j 0
  refine barriers (A:=B) (B:=fun s j => F j s) b v (fun s => ?_) i (fun s => ?_)
  · simpa only [zero_add] using (i s).sub ((k.add_const (q ^ s)).mul (i 0))
  filter_upwards [w.eventually (eventually_ge_atTop s),e s] with j a h
  exact ⟨sub_le_iff_le_add.mpr (h a).1,(h a).2⟩

#print axioms barriers
#print axioms converge

end YMCS.Marked.Corner.Freeze
