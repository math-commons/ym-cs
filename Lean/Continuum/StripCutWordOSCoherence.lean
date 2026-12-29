import StripCutWordOSWindows
import StripCutWordOSConsistent
/-! The exact empty-prefix identity makes all finite mixed-width tables consistent on the same two selectors. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}

def Windows (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ) (μ : ℝ)
    (ψ φ : ℕ → ℕ) (C : ℕ → Law) : Prop :=
  ∀ n, Selected g k (window U n) (height H n) μ ψ φ (C n)

theorem Windows.consistent (y : Windows g k X₀ H μ ψ φ C₀) (p : ∀ i, 0 < α i)
    (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R)
    (l : Tendsto L atTop atTop) (w : ∀ i, Width α R (D i) (H i)) :
    Consistent C₀ := by
  intro n b u i j
  let ι := fun t => min t n
  obtain ⟨Z,f,e,_⟩ := y n
  obtain ⟨W,x,d,_⟩ := y (n+1)
  have v : Outer (fun t => restriction ι (W t)) φ (restriction ι (C₀ (n+1)).data) :=
    fun b y i j => d.outer b y (ι i) (ι j)
  have a (t : ℕ) := restrict_local (x t) ι
  have h (t : ℕ) : Local g k (padded (window X₀ n) (D (n+1))) (height H (n+1)) t ψ
      (restriction ι (W t)) := by
    rw [← window_prefix]
    exact a t
  have o := plane_compare f h p z q r (window_width z w n) (window_width z w (n+1))
    l e.volume e.outer v u
  exact congrFun (congrFun o i) j

theorem select_windows (j : Realized g k R μ)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H i)) (U : ListWords α R L D) :
    ∃ ψ φ C, StrictMono ψ ∧ StrictMono φ ∧ Windows g k U H μ ψ φ C := by
  obtain ⟨ψ,φ,s,t,y⟩ := j α p z L a l (depth D) (height H) (window_width z w) (window U)
  choose Z C h e u b _ using y
  exact ⟨ψ,φ,C,s,t,fun n => ⟨Z n,h n,e n,u n,b n⟩⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
