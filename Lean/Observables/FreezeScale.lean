import FreezeLocal

/-!
# Ordinary shapes and signed kernels in the thermodynamic limit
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

def table (β : ℝ) (l : ℕ) (d : Axis) (r : ℕ) (L₀ : Fin m → Input → ℂ)
    (s : ℕ) (i k : Fin m) := law β l (face d r s (L₀ k) (L₀ i))

lemma within (g : Comparable φ a₀ b₀ n₀) (r s : ℕ) :
    Comparable φ a₀ b₀ (fun i => ticks r (n₀ i) s) := by
  obtain ⟨K,v,u⟩ := g
  let c := 2*(r+1)+1+2*s
  refine ⟨K+c,by omega,fun t => ?_⟩
  filter_upwards [u (t+1)] with i h
  obtain ⟨j,p,a,b,d,e⟩ := h
  have b₀ : Set.Icc j (K*j) ⊆ Set.Icc j ((K+c)*j) := Set.Icc_subset_Icc le_rfl
    (Nat.mul_le_mul_right j (Nat.le_add_right _ _))
  refine ⟨j,by omega,b₀ a,b₀ b,?_⟩
  have w := Nat.le_mul_of_pos_right c (by omega : 0 < j)
  rw [add_mul]
  unfold c at *
  unfold ticks
  constructor <;> omega

lemma heat_limit (h : Thermodynamic β l m₀ μ) (g : Comparable φ a₀ b₀ t₀) :
    Tendsto (fun i => exp (Lattice.error β l (t₀ i) (a₀ i) (b₀ i))) φ (𝓝 (m₀:ℝ)) := by
  obtain ⟨K,p,v⟩ := g
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,u⟩ := eventually_atTop.mp (h.flat K p ε e)
  filter_upwards [v N] with i g
  obtain ⟨j,b,a,c,s⟩ := g
  rw [Real.dist_eq]
  exact u j b _ s _ a _ c

lemma table_limit (h : Thermodynamic β l m₀ μ) (g : Comparable φ a₀ b₀ n₀)
    (v : ∀ i, Supported (L₀ i)) (r s : ℕ) (i k : Fin m) :
    Tendsto (fun j => pairAt β l (a₀ j) (b₀ j) r (n₀ j) L₀ s i k) φ
      (𝓝 (table β l 2 r L₀ s i k)) :=
  ((v k).face (v i) 2 r s).converges h (within g r s)

lemma scaled_limit (h : Thermodynamic β l m₀ μ) (g : Comparable φ a₀ b₀ n₀)
    (v : ∀ i, Supported (L₀ i)) (w : Tendsto Z₀ φ (𝓝 c₀)) (r s : ℕ) :
    Tendsto (fun j => scaled β l (a₀ j) (b₀ j) r (n₀ j) L₀ s (Z₀ j)) φ
      (𝓝 (m₀ * quad (table β l 2 r L₀ s) c₀)) :=
  (heat_limit h (within g r s)).mul (quad_limit w (table_limit h g v r s))

#print axioms within
#print axioms heat_limit
#print axioms table_limit
#print axioms scaled_limit

end YMCS.Marked.Corner.Freeze
