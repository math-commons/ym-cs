import BandSeed

/-!
# An operator test with no prescribed rate of band collapse
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}

structure PanelTest (β w : ℕ → ℝ) (l d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 0 < d
  seed : BandShape β w 1 l R 1 2 2 d (seedCost d)
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, d*b₀ n^2/4 ≤ cap
  limit : Tendsto b₀ atTop (𝓝 0)
  widths : ∀ n, ThreeWidths β w 1 l d (side R n) (b₀ n)

theorem PanelTest.chain (v : PanelTest β w l d R b₀)
    (a : Candidate 1 l P) (r : Profile β w 1 l P)
    (j : ∀ i, 0 < β i) (e : Tendsto β atTop (𝓝[>] 0)) :
    Chain (Stress.rect P) d R (fun n => d*b₀ n^2/4) := by
  refine ⟨v.pos,v.rank,seed_from_panel a r j e v.pos v.rank v.seed,fun _ => by positivity,
    v.small,?_,fun n =>
      (v.widths n).guard one_pos a r j e (side_pos v.pos n) v.rank (v.nn n)⟩
  simpa using ((v.limit.pow 2).const_mul (d:ℝ)).div_const 4

theorem actual (l : ℕ) :
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R x y, Nonempty (Tower β (truePrice β 1 l) 1 l R x y)) ∧
      ∀ d R b₀, PanelTest β (truePrice β 1 l) l d R b₀ → ∃ α, Ranked l d α := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  exact ⟨β,j,e,t,fun _ _ _ v => (v.chain h a j e).clovers h⟩

#print axioms PanelTest.chain
#print axioms actual

end YMCS.Five.Exterior.Slab.Band
