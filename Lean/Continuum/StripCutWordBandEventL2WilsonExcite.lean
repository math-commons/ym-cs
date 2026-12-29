import StripCutWordBandEventL2WilsonRates
/-! For a smeared family, excitation forces a positive fraction of single paths to detect a uniformly positive response. Conversely a single adaptive path suffices. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

theorem often_of_excited (w : Scales α R g L ψ φ)
    (b : LinkTests g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A) (e : Excited A) :
    ∃ i c, 0 < c ∧ Often g k α R L P Q Z ψ φ i c := by
  obtain ⟨i,c,p,h⟩ := b.first.mp e
  refine ⟨i,c/2,half_pos p,?_⟩
  filter_upwards [h,path_mean w k P Q Z i 0,path_bounded w k P Q Z i 0] with a y z l
  filter_upwards [y,z,l] with t q u v
  exact frequent p v (q.trans_eq u)

lemma often_hit (p : 0 < c) (h : Often g k α R L P Q Z ψ φ i c) :
    Hit g k α R L P Q Z ψ φ i c := by
  filter_upwards [h] with a y
  filter_upwards [y] with t e
  obtain ⟨s,q⟩ := fraction_pick (p.trans_le e)
  exact ⟨s,q.le⟩

lemma hit_signal (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    Signal g k α R L P Q Z ψ φ i (4*c^2) := by
  filter_upwards [h,sandwich w k P Q Z i 0] with a y z
  filter_upwards [y,z] with t e u
  obtain ⟨s,q⟩ := e
  exact ⟨s,_,_,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans (u s).1⟩

theorem signal_excited (w : Scales α R g L ψ φ)
    (b : Tests g k (ribbon α R L P Q Z) ψ φ A) (p : 0 < c)
    (h : Signal g k α R L P Q Z ψ φ i c) :
    Excited A ∧ 4*c ≤ ‖center (origin A (i+1))‖^2 := by
  have e : Retains g k (ribbon α R L P Q Z) ψ φ i c := by
    filter_upwards [h,sandwich w k P Q Z i 0] with a y z
    filter_upwards [y,z] with t f u
    obtain ⟨s,F,d,q⟩ := f
    exact q.trans ((u s).2 F d)
  exact ⟨b.signal.mpr ⟨i,c,p,e⟩,b.norm i c e⟩

theorem hit_excited (w : Scales α R g L ψ φ)
    (b : Tests g k (ribbon α R L P Q Z) ψ φ A) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    Excited A ∧ 16*c^2 ≤ ‖center (origin A (i+1))‖^2 := by
  obtain ⟨e,u⟩ := signal_excited w b (by positivity) (hit_signal w p h)
  exact ⟨e,by linarith only [u]⟩

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
