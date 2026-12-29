import CorrelScale
/-!
# Shrinking-cap clover correlations converge to the existing fixed-torus continuum correlations
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {R : ℝ} {n m : ℕ} {X : Samples n} {O : ℕ → Observation R n}

def even (o : Observation R n) :=
  EvenBox o.grid.sides ∧ EvenBox (Torus.cube o.grid.ref)

def measured (k : ℤ) (m : ℕ) (p : Fin n → Torus.Label) (o : Observation R n) :=
  reading o.grid.a (beta 1 o.grid.a) k o.grid.ref m p o.node

lemma physical (o : Observation R n) : o.grid.a * beta 1 o.grid.a = 4 := by
  have := o.grid.pos
  rw [beta,mul_one]
  field_simp

lemma vanish (n : ℕ) : Tendsto (error n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ)))

theorem compare_readings (k : ℤ) (v : n ≤ m) (p : Fin n → Torus.Label)
    (d : ∀ᶠ j in atTop, even (O j))
    (g : Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X))) :
    Tendsto (fun j => measured k m p (O j) - Torus.reading 1 k p (O j)) atTop (𝓝 0) := by
  have a : Tendsto (fun j => (O j).grid.a) atTop (𝓝 0) := g.fst_nhds
  have b := fun j => (O j).grid.pos
  have w := bounded_volume (W:=fun j => (O j).grid.sides) a b
    (d.mono fun _ e => e.1) (L:=X.1) g.snd_nhds.fst_nhds
  have u := bounded_volume (W:=fun j => Torus.cube (O j).grid.ref) a b
    (d.mono fun _ e => e.2) (L:=fun _ => R)
    (tendsto_pi_nhds.mpr fun _ => reference_limit (G:=fun j => (O j).grid) a)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((vanish n).comp w.grows)
  filter_upwards [ready w k v,ready u k v] with j e h
  exact compare_moment e h (physical (O j)) p (O j).node

theorem continuum (hR : 0 < R) (k : ℤ) (v : n ≤ m) (p : Fin n → Torus.Label)
    (x : X ∈ separated n) (d : ∀ᶠ j in atTop, even (O j))
    (g : Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X))) :
    Tendsto (measured k m p ∘ O) atTop (𝓝 (Continuum.correlation one_pos k hR p X)) := by
  have y := ((Continuum.correlation_limit one_pos k hR p).2 X x).2.comp
    (show Tendsto O atTop (Torus.approach fieldNode X) from tendsto_comap_iff.mpr g)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    (compare_readings k v p d g).add y

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.physical
#print axioms SiteCut.MomentCap.vanish
#print axioms SiteCut.MomentCap.compare_readings
#print axioms SiteCut.MomentCap.continuum

end FiveBox
end YMCS.Marked.FiniteLevel
