import BandTwoSeed

/-!
# Operator witnesses on two rectangular spatial tori at each doubling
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
variable {u : ℝ}

def TwoWidths (β w : ℕ → ℝ) (g : ℝ) (k : ℤ) (d : ℕ) (t e : ℝ) :=
  Thin β w g k (2*t) (1/2) 1 d e ∧ Thin β w g k (2*t) 2 (1/2) d e

lemma TwoWidths.sides (v : TwoWidths β w g k d t e) (p : 0 < g)
    (a : Candidate g k P) (r : Profile β w g k P) (j : ∀ i, 0 < β i)
    (l : Tendsto β atTop (𝓝[>] 0)) (h : 0 < t) (u : 0 < d) (m : 0 ≤ e) :
    Sides (Stress.rect P) d t (d*e^2/4) := by
  have c : 0 < 2*t := by positivity
  have b : (0:ℝ) < 1/2 := by norm_num
  have f := v.1.lower p a r j l c b one_pos u m
  have o := v.2.lower p a r j l c two_pos b u m
  simp only [one_mul,show 1/2*(2*t) = t by ring] at f o
  exact ⟨f,o⟩

structure TwoPanels (β w : ℕ → ℝ) (l d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 2 ≤ d
  seed : BandShape β w 1 l R 1 2 2 d (allowance d)
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, d*b₀ n^2 ≤ 1/256
  limit : Tendsto b₀ atTop (𝓝 0)
  widths : ∀ n, TwoWidths β w 1 l d (side R n) (b₀ n)

theorem TwoPanels.chain (v : TwoPanels β w l d R b₀)
    (a : Candidate 1 l P) (r : Profile β w 1 l P)
    (j : ∀ i, 0 < β i) (e : Tendsto β atTop (𝓝[>] 0)) :
    TwoChain (Stress.rect P) d R (fun n => d*b₀ n^2/4) := by
  have u : 0 < d := by have := v.rank;omega
  refine ⟨v.pos,v.rank,seed_two a r j e v.pos u v.seed,fun _ => by positivity,
    fun n => by linarith only [v.small n],?_,fun n =>
      (v.widths n).sides one_pos a r j e (side_pos v.pos n) u (v.nn n)⟩
  simpa using ((v.limit.pow 2).const_mul (d:ℝ)).div_const 4

theorem two_actual (l : ℕ) :
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R x y, Nonempty (Tower β (truePrice β 1 l) 1 l R x y)) ∧
      ∀ d R b₀, TwoPanels β (truePrice β 1 l) l d R b₀ → ∃ α, Ranked l d α := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  exact ⟨β,j,e,t,fun _ _ _ v => (v.chain h a j e).clovers h⟩

#print axioms TwoWidths.sides
#print axioms TwoPanels.chain
#print axioms two_actual

end YMCS.Five.Exterior.Slab.Band
