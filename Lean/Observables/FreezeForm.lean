import FreezeScale

/-!
# Decreasing positive reflected forms in the infinite lattice state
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

def Charted (d : Axis) (r : ℕ) (L₀ : Fin m → Input → ℂ) :=
  (∀ i, Supported (L₀ i)) ∧ (∀ i, Local r d (L₀ i))

def Band (β : ℝ) (l k₀ : ℕ) (q : ℝ) :=
  ∀ᶠ j in atTop, unitWeight (bareList l β j j) k₀ ≤ q

structure Forms (A : ℕ → Fin m → Fin m → ℂ) : Prop where
  symm : ∀ s i j, conj (A s i j) = A s j i
  nn : ∀ s z, 0 ≤ quad (A s) z
  dec : ∀ z, Antitone (fun s => quad (A s) z)

def Bound (A : ℕ → Fin m → Fin m → ℂ) (q : ℝ) :=
  ∀ s, ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧ quad (A s) z ≤ q ^ s * quad (A 0) z

lemma Charted.cont (y : Charted d r L₀) (i : Fin m) : Continuous (L₀ i) := (y.1 i).cont

theorem time_forms (h : Thermodynamic β l m₀ μ) (y : Charted 2 r L₀) :
    Forms (table β l 2 r L₀) := by
  choose Y W h₀ using fun j => represent h.nn l j j y.2 y.cont
  have p : 0 < (m₀:ℝ) := by exact_mod_cast h.rank
  have v (z : Fin m → ℂ) (s) := scaled_limit h cubes y.1 (tendsto_const_nhds (x:=z)) r s
  refine ⟨fun s i k => ?_,fun s z => ?_,fun z s t e => ?_⟩
  · have g := Complex.continuous_conj.continuousAt.tendsto.comp (table_limit h cubes y.1 r s i k)
    exact tendsto_nhds_unique (g.congr fun j =>
      pair_symm h.nn l j j j s y.2 y.cont i k) (table_limit h cubes y.1 r s k i)
  · exact nonneg_of_mul_nonneg_right
      (ge_of_tendsto (v z s) (.of_forall fun j => (h₀ j).nn j s z)) p
  exact (mul_le_mul_iff_right₀ p).mp
    (le_of_tendsto_of_tendsto (v z t) (v z s) (.of_forall fun j => (h₀ j).anti j z e))

theorem time_bound (h : Thermodynamic β l m₀ μ) (y : Charted 2 r L₀)
    (b : Band β l k₀ q) (e : k₀^2 < m) : Bound (table β l 2 r L₀) q := by
  intro s
  choose Y W h₀ using fun j => represent h.nn l j j y.2 y.cont
  choose Z p g using fun j => (h₀ j).rank j s e
  obtain ⟨z,o,u,v,c⟩ := Padding.unit_subsequence p
  refine ⟨z,o,?_⟩
  have a : Comparable atTop u u u := by
    refine ⟨1,le_rfl,fun n => ?_⟩
    filter_upwards [v.eventually (eventually_ge_atTop n)] with j t
    exact ⟨u j,t,by simp⟩
  have i := scaled_limit h a y.1 c r
  have w : 0 < (m₀:ℝ) := by exact_mod_cast h.rank
  apply (mul_le_mul_iff_right₀ w).mp
  rw [mul_left_comm]
  refine le_of_tendsto_of_tendsto (i s) ((i 0).const_mul _) ?_
  filter_upwards [v.eventually b] with j t
  have p₀ := bare_valid (l:ℤ) (u j) (u j) h.nn
  exact (g (u j)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (p₀.1 k₀) p₀.top.le) t s) ((h₀ (u j)).nn ..))

#print axioms Charted.cont
#print axioms time_forms
#print axioms time_bound

end YMCS.Marked.Corner.Freeze
