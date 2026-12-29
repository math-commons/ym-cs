import PeriodicAllOrders

/-!
# Recovering the sorted lattice heat list from any sequence of marked gates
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

lemma ordered (V : Cutoff.Panel) : Antitone (Cutoff.raw V) :=
  pad_down (fun _ => (basis V).nn _) (sorted V)

lemma panel_padded (e : Cutoff.Reads V β k a b j) :
    ShortTrace.Padded (fun s => Chart.signedSum β k.natAbs j (dim s a b)) (Cutoff.raw V) := by
  refine ⟨raw_nn V,ordered V,fun s c => ?_⟩
  have d := raw_sum V c
  rwa [e s c,Complex.ofReal_re] at d

theorem select (p : 0 ≤ β) (e : ∀ j, Cutoff.Reads (Y j) β k a b j) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i,
      Tendsto (fun n => Cutoff.raw (Y (ψ n)) i) atTop (𝓝 (bareList k β a b i)) := by
  let R := fun j s => Chart.signedSum β k.natAbs j (dim s a b)
  have u (j) : ShortTrace.Padded (R j) (Cutoff.raw (Y j)) := panel_padded (e j)
  have t (s) : Tendsto (fun j => R j s) atTop (𝓝 (exp (leafLog β k s a b))) := by
    rw [leafLog,exp_log (strict_trace _ p k).2]
    exact Chart.signed_limit p k _
  obtain ⟨C,h⟩ := (t 1).bddAbove_range
  have v (j) : R j 1 ≤ C := h (Set.mem_range_self j)
  obtain ⟨X,y,d,ψ,w,c⟩ := Stress.ordered_select u v
  have m : TwoStep (fun n => leafLog β k n a b) X :=
    ⟨y,d,fun n h => Stress.moment_pass u v w c h (t n)⟩
  rw [← m.unique (bare_valid k a b p)]
  exact ⟨ψ,w,c⟩

#print axioms ordered
#print axioms panel_padded
#print axioms select

end YMCS.Marked.Corner.Freeze
