import StripCutWordBandEventL2Bins
/-! On the original extraction finite probability tables of gauge-invariant measurements suffice for both properties and for a quantitative lower bound on the centered norm. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

lemma large_lower (w : Scales α R g L ψ φ) (p : 0 ≤ c)
    (h : Large g k V ψ φ i c) : Retains g k V ψ φ i c := by
  filter_upwards [bin_limit w k V i 0,h] with a b y
  filter_upwards [b,y] with t e z
  obtain ⟨n,f,q,l,x⟩ := z
  exact le_of_not_ge fun u => x.not_ge ((e c p).mpr u n f q l)

lemma large_upper (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Retains g k V ψ φ i c) : Large g k V ψ φ i (c/2) := by
  filter_upwards [bin_limit w k V i 0,h] with a b y
  filter_upwards [b,y] with t e z
  have v := mt (e (c/2) (half_pos p).le).mp ((half_lt_self p).trans_le z).not_ge
  unfold bins GaugeBins at v
  push Not at v
  exact v

structure BinTests (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (A : Law) : Prop where
  signal : Excited A ↔ ∃ i c, 0 < c ∧ Large g k V ψ φ i c
  norm : ∀ i c, 0 ≤ c → Large g k V ψ φ i c → 4*c ≤ ‖center (origin A (i+1))‖^2
  gap : ∀ m, 0 < m → (Gap A m ↔ Small g k V ψ φ m)

theorem Tests.discrete (b : Tests g k V ψ φ A) (w : Scales α R g L ψ φ) :
    BinTests g k V ψ φ A := by
  refine ⟨b.signal.trans ?_,fun i c p h => b.norm i c (large_lower w p h),?_⟩
  · constructor
    · rintro ⟨i,c,p,h⟩
      exact ⟨i,c/2,half_pos p,large_upper w p h⟩
    rintro ⟨i,c,p,h⟩
    exact ⟨i,c,p,large_lower w p.le h⟩
  intro m p
  rw [b.gap m p]
  constructor <;> intro h i r ε q
  · filter_upwards [bin_limit w k V i r,h i r ε q] with a u e
    filter_upwards [u,e] with t y z
    exact (y _ (sq_nonneg _)).mpr z
  filter_upwards [bin_limit w k V i r,h i r ε q] with a u e
  filter_upwards [u,e] with t y z
  exact (y _ (sq_nonneg _)).mp z

theorem physical_tables (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (v : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (X Y S : ℕ → ℝ) :
    let U := Rectangle.thick α R L X Y S
    ∃ ψ φ A, Original g k U (fun _ => 0) ψ φ A ∧ BinTests g k U ψ φ A := by
  obtain ⟨ψ,φ,A,d,y⟩ := physical k p z q a v l X Y S
  obtain ⟨_,u⟩ := d.unified
  exact ⟨ψ,φ,A,d,y.discrete ⟨p,z,a,q,l,u.mesh,u.volume⟩⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
