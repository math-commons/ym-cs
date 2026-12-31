import ParityGaussianStage
/-!
# The fields transported by the first phase variation

For marks X,Y and the phase H the state carries their means, three
connected pairs and the connected third response. Only the connected
clover pair and its phase variation are recentered at the identity.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Average
variable (μ : Average E) {f g h : E → ℝ}

lemma add (a : Poly f) (b : Poly g) :
    μ.eval (fun x => f x + g x) = μ.eval f + μ.eval g := by
  have d := μ.sub (a.add b) b
  simp only [add_sub_cancel_right] at d
  exact (eq_sub_iff_add_eq.mp d).symm

lemma cov_add (c : Poly h) (a : Poly f) (b : Poly g) :
    μ.cov h (fun x => f x + g x) = μ.cov h f + μ.cov h g := by
  simp only [cov,mul_add,μ.add a b,μ.add (c.mul a) (c.mul b)]
  ring

lemma cov_center (c : Poly h) (a : Poly f) (r : ℝ) :
    μ.cov h (fun x => f x - r) = μ.cov h f := by
  rw [cov_flip,cov_flip _ h f]
  simp only [cov,sub_mul,μ.sub (a.mul c) ((Poly.const r).mul c),
    μ.sub a (Poly.const r),μ.scale,μ.const]
  ring

lemma cov_zero (f : E → ℝ) : μ.cov f (fun _ => 0) = 0 := by
  simp [cov,μ.const]
end Average

structure ResponseState (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  H : E → ℝ
  X : E → ℝ
  Y : E → ℝ
  XY : E → ℝ
  HX : E → ℝ
  HY : E → ℝ
  HXY : E → ℝ
  h : Poly H
  x : Poly X
  y : Poly Y
  xy : Poly XY
  hx : Poly HX
  hy : Poly HY
  hxy : Poly HXY

namespace ResponseState

def start {h f g : E → ℝ} (c : Poly h) (a : Poly f) (b : Poly g) : ResponseState E :=
  ⟨h,f,g,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,c,a,b,
    .const 0,.const 0,.const 0,.const 0⟩

variable (s : ResponseState E) (K : Stage E F)

def response (μ : Average E) :=
  μ.third s.H s.X s.Y + μ.cov s.H s.XY + μ.cov s.X s.HY + μ.cov s.Y s.HX + μ.eval s.HXY

theorem start_response {h f g : E → ℝ} (c : Poly h) (a : Poly f) (b : Poly g) (μ : Average E) :
    (start c a b).response μ = μ.third h f g := by
  simp only [response,start,μ.cov_zero,μ.const,add_zero]

def connected (u : F) := K.mean s.XY u + K.pair s.X s.Y u

def raw (u : F) := s.response (K.law u)

def increment := s.raw K 0

theorem raw_poly : Poly (s.raw K) :=
  ((((K.poly_triple s.h s.x s.y).add (K.poly_pair s.h s.xy)).add
    (K.poly_pair s.x s.hy)).add (K.poly_pair s.y s.hx)).add (K.poly_mean s.hxy)

def advance : ResponseState F where
  H := K.mean s.H
  X := K.mean s.X
  Y := K.mean s.Y
  XY u := s.connected K u - s.connected K 0
  HX u := K.mean s.HX u + K.pair s.H s.X u
  HY u := K.mean s.HY u + K.pair s.H s.Y u
  HXY u := s.raw K u - s.increment K
  h := K.poly_mean s.h
  x := K.poly_mean s.x
  y := K.poly_mean s.y
  xy := ((K.poly_mean s.xy).add (K.poly_pair s.x s.y)).sub (.const _)
  hx := (K.poly_mean s.hx).add (K.poly_pair s.h s.x)
  hy := (K.poly_mean s.hy).add (K.poly_pair s.h s.y)
  hxy := (s.raw_poly K).sub (.const _)

theorem centered : (s.advance K).XY 0 = 0 ∧ (s.advance K).HXY 0 = 0 :=
  ⟨sub_self _,sub_self _⟩

theorem raw_average (μ : Average F) :
    μ.eval (s.raw K) = μ.eval (K.triple s.H s.X s.Y) + μ.eval (K.pair s.H s.XY) +
      μ.eval (K.pair s.X s.HY) + μ.eval (K.pair s.Y s.HX) + μ.eval (K.mean s.HXY) := by
  have a := K.poly_triple s.h s.x s.y
  have b := K.poly_pair s.h s.xy
  have c := K.poly_pair s.x s.hy
  have d := K.poly_pair s.y s.hx
  rw [← μ.add a b,← μ.add (a.add b) c,← μ.add ((a.add b).add c) d,
    ← μ.add (((a.add b).add c).add d) (K.poly_mean s.hxy)]
  rfl

theorem step (μ : Average F) :
    s.response (K.lift μ) = s.increment K + (s.advance K).response μ := by
  have u := K.poly_mean s.h
  have v := K.poly_mean s.x
  have w := K.poly_mean s.y
  have z : Poly (s.connected K) := (K.poly_mean s.xy).add (K.poly_pair s.x s.y)
  rw [response,K.third_total μ s.h s.x s.y,K.pair_total μ s.h s.xy,
    K.pair_total μ s.x s.hy,K.pair_total μ s.y s.hx,response]
  dsimp only [advance]
  rw [μ.cov_center u z,μ.cov_add v (K.poly_mean s.hy) (K.poly_pair s.h s.y),
    μ.cov_add w (K.poly_mean s.hx) (K.poly_pair s.h s.x),
    μ.sub (s.raw_poly K) (Poly.const _),μ.const,s.raw_average]
  have m : s.connected K = fun y => K.mean s.XY y + K.pair s.X s.Y y := rfl
  rw [m,μ.cov_add u (K.poly_mean s.xy) (K.poly_pair s.x s.y)]
  simp only [Stage.lift]
  ring

#print axioms start_response
#print axioms centered
#print axioms step
end ResponseState
end YMCS.Curvature.Block.Matching
end
