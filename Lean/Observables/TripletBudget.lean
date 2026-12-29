import TripletDescent

/-!
# Choose the tolerance, descent length and aspect ratio from the rank ceiling alone
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}

def cap (r : ℕ) := log ((r:ℝ)+1/8)

structure Budget (r : ℕ) (K : ℝ) (τ : ℝ) (N : ℕ) : Prop where
  positive : 0 < τ
  slack : cap r + τ ≤ log ((r:ℝ)+1/4)
  count : 128*τ*((r:ℝ)+1) ≤ 1
  exterior : ready r 1 (3440*τ)
  span : cap r < N*τ/2
  room : 6*3^N ≤ K
  length : 432*27^N*cap r ≤ τ*K

lemma cap_pos (p : 0 < r) : 0 < cap r := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast p
  exact log_pos (by linarith : 1 < (r:ℝ)+1/8)

theorem budgets (r : ℕ) :
    ∃ τ N, ∀ᶠ j in atTop, Budget r (ratio j) τ N := by
  have e : cap r < log ((r:ℝ)+1/4) := log_lt_log (by positivity) (by linarith)
  have y := (enough r 1).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have a : 0 < log ((r:ℝ)+1/4) - cap r := sub_pos.mpr e
  obtain ⟨τ,⟨c,d⟩,v,h⟩ := (y.and (Eventually.and self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a)))).exists
  have p : 0 < τ := v
  have b : τ < log ((r:ℝ)+1/4) - cap r := h
  obtain ⟨N,q⟩ := exists_nat_gt (2*cap r/τ)
  rw [div_lt_iff₀ p] at q
  refine ⟨τ,N,?_⟩
  filter_upwards [ratio_grows.eventually (eventually_ge_atTop (6*3^N)),
    ratio_grows.eventually (eventually_ge_atTop (432*27^N*cap r/τ))] with j w m
  exact ⟨p,by linarith only [b],c,d,by linarith only [q],w,
    by rw [mul_comm τ];exact (div_le_iff₀ p).mp m⟩

#print axioms cap_pos
#print axioms budgets

end YMCS.Five.Exterior.Slab.AlongTime.Window
