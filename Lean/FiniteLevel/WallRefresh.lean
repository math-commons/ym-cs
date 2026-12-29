import PinRank
/-!
# Independent Haar replacement of the first spatial slice
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

variable {n : ℕ}

def refresh (p : X × Orbit X G n) : Orbit X G n := onOrbit p.1 p.2

lemma refresh_cont : Continuous (refresh (X:=X) (G:=G) (n:=n)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd.snd
  unfold replace
  split
  · exact continuous_fst
  exact (continuous_apply i).comp continuous_snd.fst

variable [Group X] [Group G] [CompactSpace X] [CompactSpace G]
  [IsTopologicalGroup X] [IsTopologicalGroup G]
  [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
  [SecondCountableTopology X] [SecondCountableTopology G]
  {μ : Measure X} {ν : Measure G} [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem refresh_law :
    MeasurePreserving refresh (μ.prod (periodic μ ν n)) (periodic μ ν n) := by
  haveI : (periodic μ ν n).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  haveI : (μ.prod (periodic μ ν n)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  apply Bridge.preserve refresh_cont
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [refresh,onOrbit,replace]
  · intro a b
    refine Prod.ext (funext fun i => ?_) rfl
    simp [refresh,onOrbit,replace]
    split <;> rfl
  · intro a
    refine ⟨(a.1 0,a),Prod.ext (funext fun i => ?_) rfl⟩
    simp [refresh,onOrbit,replace]
    intro e
    rw [e]

theorem average_wall {f : X → ℂ} (cf : Continuous f) {H : Orbit X G n → ℂ}
    (cH : Continuous H) :
    (∫ a, f (a.1 0) * H a ∂periodic μ ν n) =
      ∫ x, f x * (∫ a, H (onOrbit x a) ∂periodic μ ν n) ∂μ := by
  have h : Continuous (fun a : Orbit X G n => f (a.1 0) * H a) :=
    (cf.comp ((continuous_apply _).comp continuous_fst)).mul cH
  rw [← Momentum.rearranged refresh_law
    (h.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_prod (fun x => f ((refresh x).1 0) * H (refresh x))
      ((h.comp refresh_cont).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [refresh,onOrbit,replace,↓reduceIte,integral_const_mul]

#print axioms refresh_cont
#print axioms refresh_law
#print axioms average_wall

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
