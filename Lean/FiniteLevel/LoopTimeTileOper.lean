import LoopTimeTileEdit
/-!
# Equal-time operator identities on the full trace probability space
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable {I : Type} {G : Grid I} {f : Filter I} {x : ∀ i, Plane.Base (G.box i)}
variable {a b : I → ℕ} {r t : ℕ} {Q : ProbabilityMeasure TraceBox}

variable [f.NeBot] (d : G.Grows f) (p : G.Spacing f) (h : Bath.EqualTime G l f Q)
include d p h

lemma agree_ae (z : Nearby G f r t) :
    ∀ᵐ v ∂(Q : Measure TraceBox), observe r v = observe t v := by
  let g := fun v : TraceBox => ‖observe r v - observe t v‖^2
  have c : Continuous g := ((observe_cont _).sub (observe_cont _)).norm.pow 2
  have u := h _ (Complex.continuous_ofReal.comp c)
  have a : Tendsto (fun i => expectation (G.beta i) l (distSq (G.loops i r) (G.loops i t))) f
      (𝓝 (∫ v, (g v : ℂ) ∂(Q : Measure TraceBox))) := by
    simp only [g,Function.comp_def,observe_value] at u
    exact u
  have j := tendsto_nhds_unique a (distance_zero d p l z)
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at j
  have v := (integral_eq_zero_iff_of_nonneg (f:=g) (fun _ => sq_nonneg _)
    (c.integrable_of_hasCompactSupport (.of_compactSpace _))).mp j
  filter_upwards [v] with y q
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp q))

theorem agreement (z : Nearby G f r t) : Joint.operator Q r = Joint.operator Q t := by
  apply ContinuousLinearMap.ext
  intro m
  apply Lp.ext
  filter_upwards [agree_ae d p h z,Joint.apply_ae Q r m,Joint.apply_ae Q t m] with v q j k
  rw [j,k,q]

theorem identity (u : Small G f a b)
    (z : ∀ᶠ i in f, G.loops i r = Spatial.box (x i) (a i) (b i)) :
    Joint.operator Q r = 1 := by
  have y := h _ (observe_cont r)
  simp only [observe_value] at y
  have m := tendsto_nhds_unique y (label_limit d p u l z)
  have hi : Integrable (fun v : TraceBox => (v r).val) (Q : Measure TraceBox) :=
    (continuous_apply r).subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : (∫ v, (v r).val ∂(Q : Measure TraceBox)) = 1 := by
    unfold observe at m
    rwa [integral_complex_ofReal,Complex.ofReal_eq_one] at m
  have k : (∫ v, 1 - (v r).val ∂(Q : Measure TraceBox)) = 0 := by
    rw [integral_sub (integrable_const _) hi,hs]
    simp
  have e := (integral_eq_zero_iff_of_nonneg
    (f:=fun v : TraceBox => 1 - (v r).val) (fun v => sub_nonneg.mpr (v r).property.2)
    ((integrable_const _).sub hi)).mp k
  apply ContinuousLinearMap.ext
  intro f₀
  apply Lp.ext
  rw [one_apply_eq_self]
  filter_upwards [e,Joint.apply_ae Q r f₀] with v q j
  rw [j,show observe r v = 1 from Complex.ofReal_eq_one.mpr (sub_eq_zero.mp q).symm,one_mul]

end Tile

#print axioms Tile.agree_ae
#print axioms Tile.agreement
#print axioms Tile.identity

end YMCS.Torus.WilsonLoop.Time
