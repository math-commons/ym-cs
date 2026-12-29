import FreezeRemote

/-!
# Uniform time exclusion in the fixed-lattice periodic state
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

def floorValue (β : ℝ) (l : ℕ) (d : Axis) (r : ℕ) (f : Input → ℂ) :=
  limUnder atTop (square β l d r f)

lemma Band.floor (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f)
    (z : e ≠ d) :
    ∃ x, (∀ s, Tendsto (fun t => (pair β l d r s (push e t f) f).re) atTop (𝓝 x)) ∧
      ∀ s, 0 ≤ square β l d r f s - x ∧
        square β l d r f s - x ≤ q ^ s * (square β l d r f 0 - x) := by
  obtain ⟨x,p⟩ := b.horizontal a h v.1 v.1 z r
  have u (s) : Tendsto (fun t => (pair β l d r s (push e t f) f).re) atTop (𝓝 x.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (p s)
  have g (s) : Tendsto (fun t => square β l d r (diff e t f) s) atTop
      (𝓝 (2 * (square β l d r f s - x.re))) :=
    ((tendsto_const_nhds.sub (u s)).const_mul 2).congr fun t => (change h v z s t).symm
  refine ⟨_,u,fun s => ?_⟩
  have y := ge_of_tendsto (g s) (.of_forall fun t => nn h (v.diff z t) s)
  have w := le_of_tendsto_of_tendsto (g s) ((g 0).const_mul (q^s))
    (.of_forall fun t => b.difference h v z s t)
  constructor <;> linarith only [y,w]

theorem Band.gap (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f) :
    0 ≤ floorValue β l d r f ∧ ∀ s, 0 ≤ square β l d r f s - floorValue β l d r f ∧
      square β l d r f s - floorValue β l d r f ≤
        q ^ s * (square β l d r f 0 - floorValue β l d r f) := by
  obtain ⟨e,z⟩ := perpendicular d
  obtain ⟨x,_,w⟩ := b.floor a h v z
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one a.1 a.2).mul_const (square β l d r f 0 - x)
  rw [zero_mul] at y
  have t : Tendsto (square β l d r f) atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (w s).1];exact (w s).2) y)
  rw [floorValue,t.limUnder_eq]
  exact ⟨ge_of_tendsto t (.of_forall (nn h v)),w⟩

lemma Band.variation (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f) (s t : ℕ) :
    square β l d r f s - square β l d r f t ≤ q ^ s * square β l d r f 0 := by
  obtain ⟨u,w⟩ := b.gap a h v
  exact (sub_le_sub_left (sub_nonneg.mp (w t).1) _).trans
    ((w s).2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ u) (pow_nonneg a.1 s)))

#print axioms Band.floor
#print axioms Band.gap
#print axioms Band.variation

end YMCS.Marked.Corner.Freeze
