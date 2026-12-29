import TorusStressMovingMark
/-! The moving multiplier property implies both one-sided tests near the base point. -/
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

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

lemma joint_drop (w : Tendsto (fun v : ι × ℝ => F v.1 v.2) (l ×ˢ 𝓝 1) (𝓝 z)) :
    NoDrop l F := by
  intro ε e
  obtain ⟨A,m,B,n,c⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp w _ (half_pos e))
  obtain ⟨d,p,r⟩ := Metric.mem_nhds_iff.mp n
  refine ⟨d,p,?_⟩
  filter_upwards [m] with i a
  have j : |F i 1 - z| < ε/2 := by
    rw [← Real.dist_eq]
    exact c a (show B 1 from n.self_of_nhds)
  have g (s : ℝ) (b : |s-1| < d) : |F i s-z| < ε/2 := by
    rw [← Real.dist_eq]
    exact c a (r (show s ∈ Metric.ball 1 d by rwa [Metric.mem_ball,Real.dist_eq]))
  constructor
  · intro u h
    have y := g u (abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
    linarith [(abs_lt.mp y).2,(abs_lt.mp j).1]
  intro u h
  have y := g u (abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
  linarith [(abs_lt.mp y).1,(abs_lt.mp j).2]

theorem PointData.drop (w : PointData k P) (e : L ∈ sizes) (a : ℝ) :
    NoDrop (approach thermalNode L) (weight a (fun q => mark q k)) :=
  joint_drop ((w.joint e (l:=(approach thermalNode L) ×ˢ 𝓝 1) (Q:=Prod.fst) tendsto_fst
    one_pos (T:=Prod.snd) tendsto_snd).const_mul a)

end YMCS.Marked.Stress
end
