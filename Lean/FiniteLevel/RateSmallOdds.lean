import RatePhysical
/-!
# Uniform bound with loss one plus an arbitrarily small constant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
lemma eventually_margin (ε : ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < log (2/x)-1-ε := by
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1),
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (log 2-1-ε))] with x j k
  rw [log_div (by norm_num) j.1.ne']
  linarith

lemma eventually_small (p : 0 < δ) : ∀ᶠ x in 𝓝[>] (0:ℝ), SmallOdds δ x := by
  have i : Tendsto (fun x : ℝ => 9*x) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using e.const_mul (9:ℝ)
  have q := i.rpow_const (.inr p.le)
  rw [zero_rpow p.ne'] at q
  filter_upwards [Ioo_mem_nhdsGT p,i.eventually (gt_mem_nhds one_pos),
    q.eventually (gt_mem_nhds (by positivity : 0 < δ^2/8)),eventually_margin (8*δ)]
    with x a b c d
  exact ⟨a.1,a.2.le,b.le,c.le,d⟩

theorem asymptotic (p : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), Gives x (log (2/x)-1-ε) := by
  let δ := min (ε/8) (1/2)
  have u : 0 < δ := by unfold δ; positivity
  have v : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have w : δ ≤ ε/8 := min_le_left _ _
  filter_upwards [eventually_small u,eventually_margin ε] with x i j
  exact law u v i j (by unfold margin; linarith)

theorem uniform_gap (p : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ {l : ℕ} {S R : ℝ}, 0 < S → 0 < R →
      Input l S R (1/(1+x)) → Certified l ((log (2/x)-1-ε)/R) := by
  filter_upwards [asymptotic p] with x i l S R u v h
  exact Gives.apply i u v le_rfl h

#print axioms eventually_small
#print axioms asymptotic
#print axioms uniform_gap
end YMCS.Marked.FiniteLevel.Rectangle.Quant
