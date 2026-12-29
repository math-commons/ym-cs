import TorusStressStart
/-! Two continuum estimates at the current physical scale propagate to every later time at sufficiently fine cutoff. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

lemma clustered_tail (S : Spectrum (rect P)) (p : 0 < d) (a : 0 < x) (b : 0 < y)
    (m : 0 < u) (w : Cluster (LimitRank.weights S z B x y) d u) :
    rest (unitWeight (S.L x y)) d B < 49*u := by
  have v := (w.1 0).mp p
  rw [rest_price S d B x y z a b,div_lt_iff₀ (by linarith)]
  nlinarith only [w.2.2,m,mul_le_mul_of_nonneg_left v m.le]

lemma at_size (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < d) (m : 0 < μ) (c : 0 < C) (i : 0 < B) (a : 0 < x) (b : 0 < y)
    (w : Cluster (LimitRank.weights S z B x y) d (C * exp (-μ*B)))
    (h : After (S.L x y) d (μ/2)) :
    ∀ᶠ q in cutFilter x y 1, LongTail k d B (μ/4) (49*C) q := by
  have v := clustered_tail S p a b (mul_pos c (exp_pos _)) w
  rw [← mul_assoc] at v
  filter_upwards [(start_tail f S i a b d).eventually (gt_mem_nhds v),
    suppression f S a b h (show μ/4 < μ/2 by linarith),
    (start_count i x y).eventually (gt_mem_nhds (show B < 2*B by linarith))]
    with q g u j
  refine long_of_start u (by positivity) (by positivity) (le_max_left _ _) j.le ?_ i
  rw [show 4*(μ/4)=μ by ring]
  exact g.le

def squareRegion (B K : ℝ) : Region := Set.Icc B (K*B) ×ˢ Set.Icc B (K*B)

lemma square_compact (B K : ℝ) : IsCompact (squareRegion B K) :=
  isCompact_Icc.prod isCompact_Icc

end YMCS.Marked.Stress
end
