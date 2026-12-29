import SquareWidthCost

/-!
# Two tests on the same positive transfer power
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β prices : ℕ → ℝ}

def Balance {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (d : ℕ) (δ : ℝ) := LocalBand A d δ ∧ d * operatorPurity A ≤ 1+δ

def AtSquare (β prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (d : ℕ) (δ : ℝ) :=
  ∃ T : Tower β prices g k R 4 4, ∃ᶠ i in atTop, Balance (atUnit T i) d δ

theorem AtSquare.costs (a : Candidate g k P) (p : 0 < g) (r : Profile β prices g k P)
    (j : ∀ i, 0 < β i) (b : Tendsto β atTop (𝓝[>] 0)) (c : 0 < R)
    (u : 0 < d) (q : δ ≤ 1/2) (z : 0 ≤ ε) (y : ε ≤ 1/2) (m : 3*d*δ ≤ ε^2)
    (v : AtSquare β prices g k R d δ) :
    Band.cost (Stress.rect P) d R (4*R) (4*R) ≤ 4*d*δ ∧
    -(64*d*ε^2) ≤ Band.cost (Stress.rect P) d (2*R) (4*R) (4*R) := by
  obtain ⟨T,f⟩ := v
  have h : (0:ℝ)<4 := by norm_num
  obtain ⟨Y,H⟩ := (unpriced p a c).lists h h
  have s : BandShape β prices g k R 1 4 4 d δ := ⟨T,f.mono fun _ w => w.1⟩
  have l := s.population r j b c h h one_pos H
  have o := le_of_tendsto_of_frequently ((panel_limit T r j b c h h H).const_mul (d:ℝ))
    (f.mono fun _ w => w.2)
  have e := twice_cost H u z y (width H u l o z y m)
  simpa only [Band.cost,Stress.rect,box,one_mul,show 2*(2*R)=4*R by ring] using
    And.intro (first_cost H u l q) e

#print axioms AtSquare.costs

end YMCS.Five.Exterior.Slab.SquareSequence
