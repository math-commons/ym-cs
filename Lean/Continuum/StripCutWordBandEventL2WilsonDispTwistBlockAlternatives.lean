import StripCutWordBandEventL2WilsonDispTwistBlockSmooth
/-! Two alternative quantitative obstructions to nontriviality, valid for any fixed integer level. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Block
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

theorem stable_rank (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (s : Stable g k α R L P Q Z ψ φ) : ScalarSpace A₀ := by
  by_contra h
  obtain ⟨i,c,p,b⟩ := Conditional.survives w d h
  obtain ⟨C,_,j⟩ := reactions w p b (y i)
  obtain ⟨o,v,l⟩ := s i
  obtain ⟨δ,q,m⟩ := l (amplitude c) (amplitude_pos p)
  obtain ⟨_,a,f⟩ := (m.and_eventually (j o v)).exists
  have t := edge_top w v
  obtain ⟨n,e,r,u,z⟩ := (a.and_eventually
    (f.and ((t.eventually (eventually_gt_atTop 0)).and
      ((t.atTop_mul_const q).eventually (eventually_ge_atTop C))))).exists
  exact incompatible (by exact_mod_cast (show (0:ℝ) < edgeScale α R P Q i (ψ n) o from u)) r e z

theorem either_rank (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (s : Stable g k α R L P Q Z ψ φ ∨ LinearEntropy g k α R L P Q Z ψ φ) :
    ScalarSpace A₀ := by
  rcases s with s|s
  · exact stable_rank w y d s
  by_contra h
  exact Block.obstruction s (departure w y d h)

end Block

end Twist

end Dispersion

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
