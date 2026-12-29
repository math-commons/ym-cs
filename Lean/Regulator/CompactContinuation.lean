import ChartSeparation
import Mathlib.Topology.TietzeExtension
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

variable {B E : Branch l M β τ A}
open scoped Matrix.Norms.L2Operator

lemma agree_near {U : Field M} (p : 0 < q) (v : Small q U)
    (h : ∀ V : Field M, Small q V → E.center V = B.center V) :
    E.center =ᶠ[𝓝 U] B.center := by
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (show U ∈ Metric.ball 1 q from (small_iff p).mp v)] with V a
  exact h V ((small_iff p).mpr a)

theorem transfer_overlap (f : Overlap B r d) (p : 0 < q) (le : q ≤ r)
    (h : ∀ V : Field M, Small q V → E.center V = B.center V) :
    Overlap E q d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro V v
    obtain ⟨i,a,b₀,c,e,s,k⟩ := f.inside V (small_mono v le)
    rw [h V v]
    have y := agree_near p v h
    refine ⟨i,a,b₀,c,e.congr y.symm,?_,k⟩
    apply s.congr_of_eventuallyEq
    have u := cont_lift.tendsto (Vacuum.coord V)
    rw [b₀] at u
    filter_upwards [u.eventually y] with w j
    exact congrArg (rawCoord l M) j
  · intro V g v w
    rw [h V v,h _ w]
    exact f.same V g (small_mono v le) (small_mono w le)
  · intro V g v w
    simp only [Branch.output,h V v,h _ w]
    exact f.action V g (small_mono v le) (small_mono w le)
  · intro V g v w
    rw [h V v]
    exact f.previous V g (small_mono v le) (small_mono w le)

lemma extend_real (F : Field M → Space (fine l M))
    (p : 0 < q) (a : ∀ V, Small q V → ContinuousAt F V) :
    ∃ G : Field M → Space (fine l M), Continuous G ∧ ∀ V, Small (q/2) V → G V = F V := by
  let S : Set (Field M) := Metric.closedBall 1 (q/2)
  have c : ContinuousOn F S := by
    intro V v
    exact (a V ((small_iff p).mpr
      ((Metric.mem_closedBall.mp v).trans_lt (half_lt_self p)))).continuousWithinAt
  obtain ⟨g,h⟩ := ContinuousMap.exists_restrict_eq
    (show IsClosed S from Metric.isClosed_closedBall) ⟨_,continuousOn_iff_continuous_restrict.mp c⟩
  exact ⟨g,g.continuous,fun V v => ContinuousMap.congr_fun h
    ⟨V,Metric.mem_closedBall.mpr ((small_iff (half_pos p)).mp v).le⟩⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
