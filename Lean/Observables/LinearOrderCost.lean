import PatchBootstrap

/-!
# Using the lowest degree on the spatially weighted substitution disk
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Metric Real
open scoped Topology Classical
namespace YMCS.Ward.Curvature
open YMCS.SpatialCost YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.RowSubstitution
open YMCS.Ward
variable {Y J X Z : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
variable {p : J → Y} {b : X → Z} {x : Z} {f : Z → Y} {r μ : ℝ} {hr : 0 ≤ r}
variable {F : Series X} {A g : X → Series J} {K B t : ℝ}

open YMCS.Torus YMCS.Torus.Prediction YMCS.Ward.Path
open YMCS.AnalyticHistory (tail axis color)
variable {M : Shape} {C : ℝ} {hm : 0 < μ}

open YMCS.ClassicalLift
variable {R : Stage J} {ε ρ : ℝ}

variable {l : ℕ+} {N : ℕ} {L : ℕ → Stage J}

variable {D q : ℝ} {W : Weight (J →₀ ℕ)} {E : Series J} {j : ℕ}


lemma gain_piece (δ : 0 ≤ q) (e : q ≤ 1)
    (h : ∀ i, cost (w p hr {f (b i)}) (A i) ≤ q)
    (s : ∀ u v, r * dist (f u) (f v) ≤ μ * dist u v)
    (low : ∀ m, (slots m).card < j → entry m F = 0) (x : Z) (hm : 0 ≤ μ)
    (m : X →₀ ℕ) :
    cost (w p hr {f x}) (block F A m) ≤ mass b x F μ m * q^j := by
  by_cases g : (slots m).card < j
  · rw [block,low m g,atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero,
      zero_mul,zeroCost]
    unfold mass;positivity
  have y : cost (w p hr (f '' footprint b x m)) (block F A m) ≤
      Real.exp (r * diam (f '' footprint b x m)) * ‖entry m F‖ * q ^ (slots m).card := by
    refine Ward.monomial p hr (slots m) (entry m F) (fun i => A i.1)
      (b:=fun i => f (b i.1)) (a:=q) (Ward.hit b x f m) ?_ δ
    intro i _
    exact h i.1
  have t := shrink hr f (footprint b x m)
    (show ∀ u v, r * dist (f u) (f v) + 0 * dist u v ≤ μ * dist u v by simpa using s) hm
  rw [zero_mul,add_zero] at t
  refine (forget p hr (anchored b x f m) _).trans (y.trans ?_)
  unfold mass
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr t) (norm_nonneg (entry m F)))
    (pow_le_pow_of_le_one δ e (Nat.le_of_not_gt g)) (by positivity) (by positivity)

theorem degree_gain [Fintype X] (δ : 0 ≤ q) (e : q ≤ 1)
    (h : ∀ i, cost (w p hr {f (b i)}) (A i) ≤ q)
    (s : ∀ u v, r * dist (f u) (f v) ≤ μ * dist u v)
    (low : ∀ m, (slots m).card < j → entry m F = 0) (x : Z) (hm : 0 ≤ μ) :
    cost (w p hr {f x}) (subst F A) ≤ cost (w b hm {x}) F * q^j := by
  have a := exists_action A (fun i => (boundNorm _ _).trans ((h i).trans e)) F
  have z : HasSum (mass b x F μ) (cost (w b hm {x}) F) :=
    (converges (w b hm {x}) F).hasSum
  refine sumLimit _ a.1.hasSum (z.mul_right (q^j)) (fun i => by unfold mass;positivity) ?_
  exact gain_piece δ e h s low x hm

def Gain (R : Stage J) (hm : 0 < μ) (j : ℕ) (D : ℝ)
    (W : Weight (J →₀ ℕ)) (E : Series J) :=
  ∃ (x : Site R.M) (F : Series (Link.Letter R.M)) (s : ℝ),
    0 ≤ s ∧ (∀ G, cost W G ≤ s * cost (localWeight R hm x) G) ∧
    s * cost (w (locate ∘ tail) hm.le {locate x}) F ≤ D ∧
    (∀ m, (slots m).card < j → entry m F = 0) ∧
    E = subst F (atSlot tail axis color R.A)

def Ceiling (R : Stage J) (hm : 0 < μ) (q : ℝ) :=
  ∀ a x j, cost (localWeight R hm x) (R.A a x j) ≤ q

theorem Gain.bound (v : Gain R hm j D W E) (δ : 0 ≤ q) (e : q ≤ 1)
    (u : Ceiling R hm q) : cost W E ≤ D*q^j := by
  obtain ⟨x,F,s,t,b,r,h,rfl⟩ := v
  have y := zero_lt_one.trans_le R.big
  have z (a b : Path.Point R.M 1) :
      μ * dist (resize R.b⁻¹ a) (resize R.b⁻¹ b) ≤ μ * dist a b := by
    rw [Path.scaled (inv_pos.mpr y).le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg
      (inv_le_one_of_one_le₀ R.big)) hm.le
  have k := degree_gain (A:=atSlot tail axis color R.A) (b:=locate ∘ tail) (p:=R.p)
    (hr:=hm.le) δ e (fun i => u i.2 i.1.1 i.1.2) z h (locate x) hm.le
  refine ((b _).trans (mul_le_mul_of_nonneg_left k t)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right r (by positivity)

#print axioms gain_piece
#print axioms degree_gain
#print axioms Gain.bound

end YMCS.Ward.Curvature
