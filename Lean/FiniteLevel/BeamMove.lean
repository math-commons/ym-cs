import BeamHeat
/-!
# Weak convergence at moving positive physical times
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

variable {ι : Type*} {l : Filter ι} {U : ι → FiniteMeasure Band} {μ : FiniteMeasure Band}

variable {t s : ℝ}

lemma moving {r : ι → ℝ} (h : 0 < t) (d : Tendsto U l (𝓝 μ))
    (w : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => heat (U i) (r i)) l (𝓝 (heat μ t)) := by
  have k := heat_cont μ h
  rw [tendsto_order]
  constructor
  · intro c p
    have e : ∀ᶠ s in 𝓝[>] t, c < heat μ s :=
      (k.tendsto.eventually (lt_mem_nhds p)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,g,q⟩ := (e.and self_mem_nhdsWithin).exists
    have v : t < s := q
    filter_upwards [(heat_tendsto d (h.trans v).le).eventually (lt_mem_nhds g),
      w.eventually (lt_mem_nhds h),w.eventually (gt_mem_nhds v)] with i j a b
    exact j.trans_le (decreasing _ a b.le)
  · intro c p
    have e : ∀ᶠ s in 𝓝[<] t, heat μ s < c ∧ 0 < s :=
      ((k.tendsto.eventually (gt_mem_nhds p)).and (lt_mem_nhds h)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s,⟨g,b⟩,q⟩ := (e.and self_mem_nhdsWithin).exists
    have v : s < t := q
    filter_upwards [(heat_tendsto d b.le).eventually (gt_mem_nhds g),
      w.eventually (lt_mem_nhds v)] with i j a
    exact (decreasing _ b a.le).trans_lt j

#print axioms moving

end Beam
end YMCS.Torus.WilsonLoop.Time
