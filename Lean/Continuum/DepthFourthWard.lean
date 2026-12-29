import DepthFourth

/-! Quartic Ward identity in the limit. The third and second derivatives
are fixed, so each gauge correction drops out of a difference. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation

open Infinitesimal

def Common (l : ℕ+) (τ : ℝ) {p : ℕ} (G : Tensor M p) :=
  ∀ x : ℕ → HistoryAt l τ M, Tendsto (fun i => (x i).n) atTop atTop → Arrives x G

variable {G : Tensor M 2} {T U : Tensor M 3}

lemma Accum.gradient4 (hl : 2 ≤ l.val) (ht : 0 < τ) (g : Common l τ G)
    (h : Accum l τ T) (a b c : Vars M) (q : Site M → Axis → ℝ) :
    quadri T a b c (Infinitesimal.gradient q) =
      -((hessian (Schur.Depth.limit l τ M) a (D₂ (generator q) 0 b c) +
        (hessian (Schur.Depth.limit l τ M) b (D₂ (generator q) 0 a c) +
         tri G a b (D₁ (generator q) 0 c))) +
        (hessian (Schur.Depth.limit l τ M) c (D₂ (generator q) 0 a b) +
         tri G a c (D₁ (generator q) 0 b) +
         tri G b c (D₁ (generator q) 0 a))) := by
  obtain ⟨x,z⟩ := h
  have y (u v : Vars M) := HistoryAt.second_limit hl ht z.1 (a := u) (b := v)
    tendsto_const_nhds tendsto_const_nhds
  have r := (g x z.1).third
  exact tendsto_nhds_unique ((z.fourth a b c (Infinitesimal.gradient q)).congr
    fun i => Infinitesimal.quartic (Inputs.solved (x i).live) q a b c)
    (((y _ _).add ((y _ _).add (r _ _ _))).add
      (((y _ _).add (r _ _ _)).add (r _ _ _))).neg

lemma Accum.replace4 (hl : 2 ≤ l.val) (ht : 0 < τ) (g : Common l τ G)
    (h : Accum l τ T) (j : Accum l τ U)
    {a b c d e f i k : Vars M}
    {q₁ q₂ q₃ q₄ : Site M → Axis → ℝ}
    (a₁ : a-e = Infinitesimal.gradient q₁) (a₂ : b-f = Infinitesimal.gradient q₂)
    (a₃ : c-i = Infinitesimal.gradient q₃) (a₄ : d-k = Infinitesimal.gradient q₄) :
    quadri (T-U) a b c d = quadri (T-U) e f i k := by
  have front (x y z w) : quadri (T-U) x y z w = quadri (T-U) y x z w := by
    rw [quadri_sub,quadri_sub,h.perm12 x y z w,j.perm12 x y z w]
  have mid (x y z w) : quadri (T-U) x y z w = quadri (T-U) x z y w := by
    rw [quadri_sub,quadri_sub,h.perm23 x y z w,j.perm23 x y z w]
  have back (x y z w) : quadri (T-U) x y z w = quadri (T-U) x y w z := by
    rw [quadri_sub,quadri_sub,h.perm34 x y z w,j.perm34 x y z w]
  have go (x y z w t) (q) (u : w-t = Infinitesimal.gradient q) :
      quadri (T-U) x y z w = quadri (T-U) x y z t := by
    rw [← sub_eq_zero,← quadri_last,u,quadri_sub,h.gradient4 hl ht g,j.gradient4 hl ht g,sub_self]
  rw [go a b c d k _ a₄,back a b c k,go a b k c i _ a₃,back a b k i,
    mid a b i k,back a i b k,go a i k b f _ a₂,back a i k f,mid a i f k,
    front a f i k,mid f a i k,back f i a k,go f i k a e _ a₁,
    back f i k e,mid f i e k,front f e i k]

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
