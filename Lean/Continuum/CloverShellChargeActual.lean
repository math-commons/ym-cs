import CloverShellChargeOrder
/-! The shortening bound for the actual signed expectation holds at every integer level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

def penalty (β : ℝ) (k : ℤ) (s u a b : ℕ) :=
  resizeLog (fun N => (Z N β k).re) s u a b

lemma penalty_limit (p : 0 ≤ β) (k : ℤ) (s u a b : ℕ) :
    Tendsto (fun j => resizeLog (Chart.signedSum β k.natAbs j) s u a b) atTop
      (𝓝 (penalty β k s u a b)) := by
  have q (N : Shape) := (signed_limit p k N).log (strict_trace N p k).2.ne'
  exact (q _).sub ((q _).const_mul _)

theorem signed_step (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : block r 2 f)
    (hs : span r i ≤ s) (hm : 2*(r+1) ≤ m) (hd : 2*(r+1) ≤ d) :
    readout β k (dim s m d) f ^ (2*i) ≤
      readout β k (dim (span r i) m d) (expand r 2 i f) *
        Real.exp (penalty β k s (span r i) m d) :=
  le_of_tendsto_of_tendsto' ((entry_limit p k _ _).pow (2*i))
    ((entry_limit p k _ _).mul (Real.continuous_exp.continuousAt.tendsto.comp (penalty_limit p k s (span r i) m d)))
    (fun j => single_step p k.natAbs j h z hs hm hd)

lemma change_first (p : 0 ≤ β) (k : ℤ) (s m d : ℕ) (f : Probe) :
    readout β k (dim s m d) f = readout β k (dim m s d) (relabel first f) := by
  have e : dim s m d = dim m s d ∘ first := by funext i; fin_cases i <;> rfl
  rw [e,read_order p]

lemma change_second (p : 0 ≤ β) (k : ℤ) (s m d : ℕ) (f : Probe) :
    readout β k (dim s m d) f = readout β k (dim d m s) (relabel second f) := by
  have e : dim s m d = dim d m s ∘ second := by funext i; fin_cases i <;> rfl
  rw [e,read_order p]

end Unpaired

end YMCS.Marked.Shell
end
