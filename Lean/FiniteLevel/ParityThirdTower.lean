import ParityGaussianPolynomial
/-!
# Total covariance and total third cumulance on polynomial observables

The order of the arguments agrees with Response.third. Each product
inside the outer average is polynomial, so linearity is needed only
on that class. No conditional independence of insertions is assumed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Average (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : (E → ℝ) → ℝ
  sub : ∀ {f g}, Poly f → Poly g →
    eval (fun x => f x - g x) = eval f - eval g
  const : ∀ c, eval (fun _ => c) = c
  scale : ∀ c f, eval (fun x => c * f x) = c * eval f

namespace Average
variable (μ : Average E)

def cov (f g : E → ℝ) :=
  μ.eval (fun x => f x * g x) - μ.eval f * μ.eval g

def third (h f g : E → ℝ) :=
  μ.cov h (fun x => f x * g x) - μ.eval f * μ.cov h g - μ.cov h f * μ.eval g

lemma cov_flip (f g : E → ℝ) : μ.cov f g = μ.cov g f := by
  rw [cov,cov,mul_comm (μ.eval f)]
  simp only [mul_comm]

theorem swap (h f g : E → ℝ) : μ.third h f g = μ.third h g f := by
  rw [third,third,show (fun x => f x * g x) = (fun x => g x * f x) from
    funext fun _ => mul_comm _ _]
  ring

theorem constant (c : ℝ) (f g : E → ℝ) : μ.third (fun _ => c) f g = 0 := by
  simp only [third,cov,μ.const,μ.scale,sub_self,mul_zero,zero_mul]

def gaussian [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [IsGaussian ν] : Average E where
  eval f := ∫ x, f x ∂ν
  sub a b := integral_sub (a.integrable ν) (b.integrable ν)
  const _ := by simp
  scale _ _ := integral_const_mul _ _

theorem response [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [IsGaussian ν] (h f g : E → ℝ) :
    (gaussian ν).third h f g = Jet.Response.third ν h f g := rfl
end Average

structure Stage (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  law : F → Average E
  closed : ∀ {f}, Poly f → Poly (fun y => (law y).eval f)

namespace Stage
variable (K : Stage E F) (μ : Average F) {h f g : E → ℝ}

def mean (f : E → ℝ) := fun y : F => (K.law y).eval f
def pair (f g : E → ℝ) (y : F) := (K.law y).cov f g
def triple (h f g : E → ℝ) (y : F) := (K.law y).third h f g

lemma poly_mean (a : Poly f) : Poly (K.mean f) := K.closed a
lemma poly_pair (a : Poly f) (b : Poly g) : Poly (K.pair f g) :=
  (K.poly_mean (a.mul b)).sub ((K.poly_mean a).mul (K.poly_mean b))
lemma poly_triple (c : Poly h) (a : Poly f) (b : Poly g) : Poly (K.triple h f g) :=
  ((K.poly_pair c (a.mul b)).sub ((K.poly_mean a).mul (K.poly_pair c b))).sub
    ((K.poly_pair c a).mul (K.poly_mean b))

def lift : Average E where
  eval f := μ.eval (K.mean f)
  sub a b :=
    (congrArg μ.eval (funext fun y => (K.law y).sub a b)).trans
      (μ.sub (K.closed a) (K.closed b))
  const c := (congrArg μ.eval (funext fun y => (K.law y).const c)).trans (μ.const c)
  scale c f := (congrArg μ.eval (funext fun y => (K.law y).scale c f)).trans
    (μ.scale c (K.mean f))

theorem pair_total (a : Poly f) (b : Poly g) :
    (K.lift μ).cov f g = μ.eval (K.pair f g) + μ.cov (K.mean f) (K.mean g) := by
  have e := μ.sub (K.poly_mean (a.mul b)) ((K.poly_mean a).mul (K.poly_mean b))
  have p : μ.eval (K.pair f g) = μ.eval (K.mean (fun x => f x * g x)) -
      μ.eval (fun y => K.mean f y * K.mean g y) := e
  rw [p]
  simp only [Average.cov,lift]
  ring

theorem third_total (c : Poly h) (a : Poly f) (b : Poly g) :
    (K.lift μ).third h f g = μ.eval (K.triple h f g) +
      μ.third (K.mean h) (K.mean f) (K.mean g) +
      μ.cov (K.mean f) (K.pair h g) + μ.cov (K.mean g) (K.pair h f) +
      μ.cov (K.mean h) (K.pair f g) := by
  have pair_avg {u v : E → ℝ} (p : Poly u) (q : Poly v) :
      μ.eval (K.pair u v) = μ.eval (K.mean (fun x => u x * v x)) -
        μ.eval (fun y => K.mean u y * K.mean v y) :=
    μ.sub (K.poly_mean (p.mul q)) ((K.poly_mean p).mul (K.poly_mean q))
  have mixed {u v w : E → ℝ} (p : Poly u) (q : Poly v) (r : Poly w) :
      μ.eval (fun y => K.mean u y * K.pair v w y) =
        μ.eval (fun y => K.mean u y * K.mean (fun x => v x * w x) y) -
        μ.eval (fun y => K.mean u y * (K.mean v y * K.mean w y)) := by
    rw [← μ.sub ((K.poly_mean p).mul (K.poly_mean (q.mul r)))
      ((K.poly_mean p).mul ((K.poly_mean q).mul (K.poly_mean r)))]
    simp only [pair,Average.cov,mean,mul_sub]
  have e : μ.eval (K.triple h f g) = μ.eval (K.pair h (fun x => f x * g x)) -
      μ.eval (fun y => K.mean f y * K.pair h g y) -
      μ.eval (fun y => K.mean g y * K.pair h f y) := by
    rw [← μ.sub (K.poly_pair c (a.mul b)) ((K.poly_mean a).mul (K.poly_pair c b)),
      ← μ.sub ((K.poly_pair c (a.mul b)).sub ((K.poly_mean a).mul (K.poly_pair c b)))
        ((K.poly_mean b).mul (K.poly_pair c a))]
    unfold triple Average.third
    simp only [mean,pair,mul_comm]
  rw [e]
  simp only [Average.third,Average.cov,lift]
  rw [pair_avg c (a.mul b),pair_avg c b,pair_avg c a,pair_avg a b,
    mixed c a b]
  ring

#print axioms Average.constant
#print axioms Average.swap
#print axioms Average.response
#print axioms pair_total
#print axioms third_total
end Stage
end YMCS.Curvature.Block.Matching
end
