import LoopTimeTileInner
/-!
# Macroscopic history tests with a sublinear-area rectangular modification at an outer end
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

variable [f.NeBot] [CompleteSpace E] (p : G.Spacing f) (h : G.HasLimit f l S) (A : Model S E)

lemma expand (A B : Spatial N) (β : ℝ) (l : ℕ) :
    expectation β l (fun U => A.value U * A.value U) -
      expectation β l (fun U => A.value U * B.value U) -
      (expectation β l (fun U => B.value U * A.value U) -
      expectation β l (fun U => B.value U * B.value U)) =
      expectation β l (distSq A B) := by
  have x := A.continuous
  have y := B.continuous
  erw [minus_mean _ _ (x.mul x) (x.mul y),minus_mean _ _ (y.mul x) (y.mul y),
    minus_mean _ _ ((x.mul x).sub (x.mul y)) ((y.mul x).sub (y.mul y))]
  refine congrArg _ (funext fun U => ?_)
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [distSq,Complex.ofReal_pow,← Complex.mul_conj',map_sub,
    show conj (A.value U) = _ from A.real U,show conj (B.value U) = _ from B.real U]
  ring

include h in
omit [f.NeBot] in
lemma distance_limit (r t : ℕ) :
    Tendsto (fun i => expectation (G.beta i) l (distSq (G.loops i r) (G.loops i t))) f
      (𝓝 ⟪A.M r A.vacuum - A.M t A.vacuum,A.M r A.vacuum - A.M t A.vacuum⟫_ℂ) := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  refine (((pair_limit h A r r).sub (pair_limit h A r t)).sub
    ((pair_limit h A t r).sub (pair_limit h A t t))).congr fun i => ?_
  exact expand _ _ _ _

include h p in
theorem same_vector (z : Nearby G f r t) : A.M r A.vacuum = A.M t A.vacuum := by
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (tendsto_nhds_unique
    (distance_limit h A r t) (distance_zero h.grows p l z))

include h p in
theorem vacuum (u : Small G f a b)
    (z : ∀ᶠ i in f, G.loops i r = Spatial.box (x i) (a i) (b i)) :
    A.M r A.vacuum = A.vacuum := by
  have w := tendsto_nhds_unique (single_limit h A r) (label_limit h.grows p u l z)
  have k := ((A.M r).le_of_opNorm_le (A.short r) A.vacuum).trans_eq
    (by rw [A.vacuum_unit,one_mul])
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have j := norm_sub_sq (A.M r A.vacuum) A.vacuum (𝕜:=ℂ)
  rw [A.vacuum_unit,inner_re_symm,w] at j
  norm_num at j
  nlinarith [norm_nonneg (A.M r A.vacuum),norm_nonneg (A.M r A.vacuum - A.vacuum)]

end Tile

#print axioms Tile.expand
#print axioms Tile.distance_limit
#print axioms Tile.same_vector
#print axioms Tile.vacuum

end YMCS.Torus.WilsonLoop.Time
