import StripCutWordBandEventL2WilsonRamp
/-! A smeared rectangle is the exact uniform average of the shifted traces of its individual detour paths. Signed slopes commute with this average. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

open Rectangle

def path (x : Plane.Base N) (m n : ℕ) (s : Choices N r) : C(Links N,SU) :=
  ⟨fun u => loop (Rectangle.modify s u) x m n,(loop_cont x m n).comp (modify_cont s)⟩

lemma path_based (x : Plane.Base N) (m n : ℕ) (s : Choices N r) :
    Based x (path x m n s) := staple_based x m n s

def mean {J : Type} [Fintype J] (a : J → ℝ) := (∑ j, a j) / Fintype.card J

lemma mean_pick {J : Type} [Fintype J] [Nonempty J] (a : J → ℝ) :
    ∃ j, mean a ≤ a j := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have p : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  refine ⟨j,(div_le_iff₀ p).mpr ?_⟩
  exact (sum_le_sum (s:=univ) h).trans_eq (by simp [mul_comm])

lemma mean_score {J : Type} [Fintype J] (f : J → Mask X) :
    score ρ (ν.rnDeriv ρ) (fun x => mean fun j => (f j).f x) =
      mean fun j => score ρ (ν.rnDeriv ρ) (f j).f := by
  have h (j : J) (_ : j ∈ (univ : Finset J)) :
      Integrable (fun x => (f j).f x * ν.rnDeriv ρ x) ρ :=
    integral_mask measurable_id (SignedMeasure.integrable_rnDeriv _ _) (f j)
  simp only [score,mean,div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finsetSum _ h]

theorem pick_path (μ₀ : Measure (Links N)) (ν₀ : SignedMeasure (Links N))
    (x : Plane.Base N) (m n r : ℕ) :
    ∃ s : Choices N r, score μ₀ (ν₀.rnDeriv μ₀) (Rectangle.spread x m n r).f ≤
      score μ₀ (ν₀.rnDeriv μ₀) (ramp (path x m n s)).f := by
  have e := mean_score (ρ:=μ₀) (ν:=ν₀) (fun s : Choices N r => ramp (path x m n s))
  obtain ⟨s,h⟩ := mean_pick (fun s : Choices N r =>
    score μ₀ (ν₀.rnDeriv μ₀) (ramp (path x m n s)).f)
  exact ⟨s,e.trans_le h⟩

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
