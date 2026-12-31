import ParityResponseFields
/-!
# Connected products as single integrals
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YMCS.Curvature.Block.Matching
open YMCS.Curvature.Jet.Response

open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def Integrates (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = c

namespace Integrates
variable {f g h : Ω → ℝ} {a b : ℝ}

lemma add (u : Integrates μ f a) (v : Integrates μ g b) :
    Integrates μ (fun x => f x + g x) (a+b) :=
  ⟨u.1.add v.1,by rw [integral_add u.1 v.1,u.2,v.2]⟩

lemma sub (u : Integrates μ f a) (v : Integrates μ g b) :
    Integrates μ (fun x => f x - g x) (a-b) :=
  ⟨u.1.sub v.1,by rw [integral_sub u.1 v.1,u.2,v.2]⟩

lemma scale (u : Integrates μ f a) (c : ℝ) :
    Integrates μ (fun x => c * f x) (c*a) :=
  ⟨u.1.const_mul _,by rw [integral_const_mul,u.2]⟩

def centered (μ : Measure Ω) (f : Ω → ℝ) (x : Ω) := f x - ∫ y, f y ∂μ

theorem pair (i : Integrable g μ) (p : Integrable (fun x => f x * g x) μ) :
    Integrates μ (fun x => centered μ f x * g x) (cov μ f g) := by
  simp only [centered,sub_mul,cov]
  exact (sub (μ:=μ) (f:=fun x => f x * g x) ⟨p,rfl⟩
    (scale (f:=g) ⟨i,rfl⟩ _))

theorem triple [IsProbabilityMeasure μ] (a : Integrable f μ) (b : Integrable g μ)
    (c : Integrable h μ) (ab : Integrable (fun x => f x * g x) μ)
    (ac : Integrable (fun x => f x * h x) μ) (bc : Integrable (fun x => g x * h x) μ)
    (abc : Integrable (fun x => f x * (g x * h x)) μ) :
    Integrates μ (fun x => centered μ f x * (centered μ g x * centered μ h x))
      (third μ f g h) := by
  have z : Integrates μ (centered μ f) 0 := by
    refine ⟨a.sub (integrable_const _),?_⟩
    rw [show centered μ f = fun x => f x - ∫ y, f y ∂μ from rfl,
      integral_sub a (integrable_const _)]
    simp
  let u := ∫ x, g x ∂μ
  let v := ∫ x, h x ∂μ
  have k := (((pair bc abc).sub ((pair c ac).scale u)).sub
    ((pair b ab).scale v)).add (z.scale (u*v))
  simp only [mul_zero,add_zero] at k
  rw [third,mul_comm (cov μ f g)]
  convert k using 1
  funext x
  unfold centered u v
  ring

#print axioms pair
#print axioms triple
end Integrates
end YMCS.Curvature.Block.Matching
end
