import FreezeActual

/-!
# Comparable empty lengths force the last retained spectral weight to one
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

lemma comparable_top (g : Comparable φ a₀ b₀ t₀) : Tendsto t₀ φ atTop := by
  obtain ⟨_,_,v⟩ := g
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [v n] with i u
  obtain ⟨j,h,_,_,b⟩ := u
  exact h.trans b.1

lemma heat_top (h : Thermodynamic β l (m₀+1) μ) (g : Comparable φ a₀ b₀ t₀) :
    Tendsto (fun i => unitWeight (bareList l β (a₀ i) (b₀ i)) m₀ ^ (2*t₀ i)) φ (𝓝 1) := by
  obtain ⟨K,p,v⟩ := g
  obtain ⟨D,_,w⟩ := h.heat (2*K) (by omega)
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (exponential h.rate).1 (exponential h.rate).2).const_mul D
  rw [mul_zero] at y
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,i⟩ := eventually_atTop.mp ((w.and (eventually_ge_atTop 2)).and
    (y.eventually (gt_mem_nhds e)))
  filter_upwards [v N] with j t
  obtain ⟨m,p,a,b,c,d⟩ := t
  obtain ⟨⟨q,z⟩,o⟩ := i m p
  have u : 2 ≤ 2*t₀ j := by omega
  have k : Set.Icc m (K*m) ⊆ Set.Icc m (2*K*m) :=
    Set.Icc_subset_Icc le_rfl (by rw [mul_assoc];omega)
  have t := q (2*t₀ j) ⟨by omega,by rw [mul_assoc];omega⟩ (a₀ j) (k a) (b₀ j) (k b)
  have r₀ := Five.Exterior.Counts.deficit_single h.nn u l (Nat.lt_succ_self m₀) (a₀ j) (b₀ j)
  have s := Five.Exterior.Counts.valid (bare_valid (l:ℤ) (a₀ j) (b₀ j) h.nn) u
  erw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    ((s.order (Nat.zero_le m₀)).trans_eq s.first))]
  refine (r₀.trans t).trans_lt ?_
  rw [mul_comm (-μ),exp_nat_mul]
  exact o

lemma across (h : Thermodynamic β l (m₀+1) μ) (g : Comparable φ a₀ b₀ t₀) :
    ∃ q ∈ Set.Ico (0:ℝ) 1, ∀ᶠ i in φ,
      unitWeight (bareList l β (a₀ i) (b₀ i)) (m₀+1) ≤ q := by
  obtain ⟨N,z⟩ := h.restart.exists
  obtain ⟨_,_,v⟩ := g
  refine ⟨_,exponential z.rate,?_⟩
  filter_upwards [v N] with i t
  obtain ⟨_,c,a,b,_⟩ := t
  exact z.gap (c.trans a.1) (c.trans b.1) le_rfl

#print axioms comparable_top
#print axioms heat_top
#print axioms across

end YMCS.Marked.Corner.Freeze
