import StripCutWordBandEventReference
/-! Positivity on individual spatial-link events gives an ordinary probability measure by the Jordan decomposition. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

lemma positive_real (e : ∀ S, MeasurableSet S → 0 ≤ ν S)
    {S : Set X} (h : MeasurableSet S) :
    ν.toJordanDecomposition.posPart.real S = ν S := by
  obtain ⟨U,a,_,c⟩ := endpoints ν
  have v : ν.toJordanDecomposition.negPart.real S ≤ minus ν :=
    measureReal_mono (Set.subset_univ S)
  have q := e _ a.compl
  rw [c] at q
  have z := le_antisymm (v.trans (neg_nonneg.mp q)) measureReal_nonneg
  rw [parts h,z,sub_zero]

def law (β : ℝ) (k : ℤ) (A B m n : ℕ) :=
  (reference β k A B m n).toJordanDecomposition.posPart

theorem law_event (p : 0 ≤ β) (k : ℤ) (m n : ℕ) {S : Set (SliceSpace A B)}
    (h : MeasurableSet S) :
    (law β k A B m n).real S = marked β k (flag S h) m n := by
  have e := ref_represents p k A B m n
  rw [e.event S h]
  apply positive_real _ h
  intro U a
  rw [← e.event U a]
  obtain ⟨x,y,z⟩ := sandwich p k (flag U a) m n
  exact ((sq_nonneg _).trans x).trans (y.trans z)

theorem law_probability (p : 0 ≤ β) (k : ℤ) (A B m n : ℕ) :
    IsProbabilityMeasure (law β k A B m n) := by
  refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  change (law β k A B m n).real Set.univ = 1
  rw [law_event p k m n MeasurableSet.univ,flag_all,marked]
  exact (congrArg Complex.re (blank_entry p k A B 0 m n)).trans Complex.one_re

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
