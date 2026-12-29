import TorusStressSix
/-! A local equality between products of scalar traces extends along the whole positive axis. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}

lemma extend_line (a : HeatList f X) (b : HeatList g Y) (c : HeatList h Z)
    (p : 0 < x) (m : ∀ᶠ z in 𝓝 x, f z + g z = 2*h z)
    (q : 0 < t) : f t + g t = 2*h t := by
  let F := fun z => continuation X z * continuation Y z
  let G := fun z => continuation Z z * continuation Z z
  have i : AnalyticOnNhd ℂ F rightPlane := fun _ e => (a.analytic _ e).mul (b.analytic _ e)
  have j : AnalyticOnNhd ℂ G rightPlane := fun _ e => (c.analytic _ e).mul (c.analytic _ e)
  have r : ∀ᶠ z : ℝ in 𝓝[>] x, (z:ℂ) ∈ {u | F u = G u} \ {(x:ℂ)} := by
    filter_upwards [m.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z l h₀
    have v : x < z := h₀
    have d := p.trans v
    refine ⟨?_,fun e => v.ne' (Complex.ofReal_injective e)⟩
    change continuation X z * continuation Y z = continuation Z z * continuation Z z
    rw [a.read d,b.read d,c.read d,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← exp_add,← exp_add,l,two_mul]
  have y₀ := Complex.continuous_ofReal.continuousAt.tendsto (x:=x)
  have e := mem_closure_of_tendsto (y₀.mono_left nhdsWithin_le_nhds) r
  have y₁ := i.eqOn_of_preconnected_of_mem_closure j
    (convex_halfSpace_re_gt 0).isPreconnected (show (x:ℂ) ∈ rightPlane from p) e
    (show (t:ℂ) ∈ rightPlane from q)
  unfold F G at y₁
  rw [a.read q,b.read q,c.read q,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← exp_add,← exp_add] at y₁
  rw [two_mul]
  exact Real.exp_injective (Complex.ofReal_injective y₁)

end YMCS.Marked.Stress
end
