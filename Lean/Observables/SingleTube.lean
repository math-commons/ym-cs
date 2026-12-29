import SingleScore

/-!
# Analytic limits on the crossed heat interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open YMCS.Marked.Strip
variable {B D : ι → ℝ → ℝ}

def arc (L : ℝ) := Set.Ioo (1/4) L

/-- The limit also applies at moving real arguments. -/
structure Tube (U : Ultrafilter ι) (L : ℝ) (B : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ f (arc L)
  moves : ∀ {x}, x ∈ arc L → ∀ {v : ι → ℝ}, Tendsto v (U:Filter ι) (𝓝 x) →
    Tendsto (fun i => B i (v i)) (U:Filter ι) (𝓝 (f x))

lemma Tube.at_point (a : Tube U L B f) (e : x ∈ arc L) :
    Tendsto (fun i => B i x) (U:Filter ι) (𝓝 (f x)) := a.moves e tendsto_const_nhds

theorem heat_tube (a : ∀ i, ∃ X, HeatList (B i) X)
    (b : ∀ᶠ i in (U:Filter ι), ∀ x ∈ arc L, B i x ≤ C) :
    ∃ f, Tube U L (fun i x => exp (B i x)) f := by
  choose Y w using a
  let Z i := continuation (Y i)
  have o := slab_open (1/4) L
  have p (z) (q : z ∈ slice (1/4) L) : z ∈ rightPlane :=
    lt_trans (by norm_num : (0:ℝ) < 1/4) q.1
  have h : ∀ᶠ i in (U:Filter ι), BoundedOn (slice (1/4) L) (exp C) (Z i) := by
    filter_upwards [b] with i k
    refine ⟨fun z q => ((w i).analytic z (p z q)).differentiableAt.differentiableWithinAt,
      fun z q => ((w i).upper z (p z q)).trans (exp_le_exp.mpr (k z.re q))⟩
  obtain ⟨G,d⟩ := normal_family o h
  refine ⟨fun x => (G x).re,fun x e =>
    (d.regular.regular.analyticOnNhd o (x:ℂ) e).re_ofReal,?_⟩
  intro x e v l
  have j := moving o d.uniform d.regular.regular.continuousOn
    (show (x:ℂ) ∈ slice (1/4) L from e) ((Complex.continuous_ofReal.tendsto x).comp l)
  apply ((Complex.continuous_re.tendsto _).comp j).congr'
  have t := lt_trans (by norm_num : (0:ℝ) < 1/4) e.1
  filter_upwards [l.eventually (lt_mem_nhds t)] with i k
  have m := congrArg Complex.re ((w i).read k)
  rw [Complex.ofReal_re] at m
  exact m

lemma Tube.product (a : Tube U L B f) (b : Tube U L D g) :
    Tube U L (fun i x => B i x * D i x) (fun x => f x * g x) :=
  ⟨fun x e => (a.analytic x e).mul (b.analytic x e),fun {_} e {_} k =>
    (a.moves e k).mul (b.moves e k)⟩

lemma Tube.minus (a : Tube U L B f) (b : Tube U L D g) :
    Tube U L (fun i x => B i x - D i x) (fun x => f x - g x) :=
  ⟨fun x e => (a.analytic x e).sub (b.analytic x e),fun {_} e {_} k =>
    (a.moves e k).sub (b.moves e k)⟩

lemma Tube.divide (a : Tube U L B f) (c : ℝ) :
    Tube U L (fun i x => B i x / c) (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact a.product ⟨fun _ _ => analyticAt_const,fun {_} _ {_} _ => tendsto_const_nhds⟩

#print axioms Tube.at_point
#print axioms heat_tube
#print axioms Tube.product
#print axioms Tube.minus
#print axioms Tube.divide

end YMCS.Five.Exterior.OneSquare
