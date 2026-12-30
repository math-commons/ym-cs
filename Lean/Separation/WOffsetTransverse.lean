import WOffsetShift
/-! A single separated projection suffices with a continuous transverse test. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

variable {L : ℕ → ℕ → ℕ} {p q : ℕ} {C : Date × Area → ℂ} {ρ : ℝ} {z : Area}
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (g : Response M b₀ k L p q α γ C)

namespace Projection

variable (J : Projection) {t : Date}

lemma fixed_line (m : RefinesSpace M) {G : Area → ℂ} (a : Continuous G)
    (F : C(UnitAddCircle,ℂ)) :
    Tendsto (fun i => J.line F (fun y : Plane.Base (M i) => G (chart _ y)) 0) atTop
      (𝓝 (∫ y, F (J.side y) * G (J.splice 0 y) ∂areaLaw)) := by
  let U : C(Area,ℂ) := ⟨fun y => F (J.side y) * G (J.splice 0 y),
    (F.continuous.comp J.side_cont).mul (a.comp J.continuous_slice)⟩
  refine (avg_limit m U).congr fun i => ?_
  simp only [line,probeSum,avg,project,map_zero,add_zero,div_mul_eq_mul_div]
  rfl

include d g

theorem transverse_limit (m : RefinesSpace M) (h : Near (span M) atTop u t.val)
    (b : Gap α γ (J.normal z)) (l : Tendsto (fun i => chart _ (v i)) atTop (𝓝 z))
    (F : C(UnitAddCircle,ℂ)) :
    Tendsto (fun i => J.line F (plate M b₀ k L p q i (u i) (v i)) 0) atTop
      (𝓝 (∫ y, F (J.side y) * C (t,z-J.splice 0 y) ∂areaLaw)) := by
  let G := fun y => C (t,z-y)
  have a : Continuous G := g.joint.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have w := (g.tested t u h z v l).residual m a
  have e := J.fixed_line m a F
  suffices r : Tendsto (fun i => J.line F (fun y => plate M b₀ k L p q i (u i) (v i) y -
      G (chart _ y)) 0) atTop (𝓝 0) by
    have s := r.add e
    rw [zero_add] at s
    simpa only [line,probeSum,mul_sub,sum_sub_distrib,sub_add_cancel] using! s
  apply J.line_zero m w _ F
  intro j e x h₀ y
  have i := J.axis_stable (d.pull e) (t:=t) (h.pull e) b
    (v:=fun i => v (j i)) (l.comp e) (x:=x) h₀ y
  have f := J.cont_small (x:=fun i => chart _ (x i)) h₀ (fun i => chart _ (y i)) a
  have s := i.sub f
  rw [sub_zero] at s
  refine s.congr fun n => ?_
  rw [sub_sub_sub_comm (plate _ _ _ _ _ _ _ _ _ _)]
  simp only [plate,displacement,sub_sub_sub_cancel_right,project,map_zero]
  rfl

end Projection

#print axioms Projection.transverse_limit

end YMCS.Torus.WilsonLoop.Time.Separation
