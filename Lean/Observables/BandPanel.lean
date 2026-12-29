import BandRange

/-!
# Control the three count floors through the first and d-th weights alone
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

def Thin (β w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R x y : ℝ) (d : ℕ) (e : ℝ) :=
  ∃ T : Tower β w g k R x y, ∃ᶠ i in atTop, T.list i 0 ≤ (1+e) * T.list i (d-1)

lemma Thin.lower (v : Thin β w g k R x y d e) (p : 0 < g) (a : Candidate g k P)
    (r : Profile β w g k P) (j : ∀ i, 0 < β i) (l : Tendsto β atTop (𝓝[>] 0))
    (c : 0 < R) (i : 0 < x) (k' : 0 < y) (u : 0 < d) (m : 0 ≤ e) :
    -((d:ℝ)*e^2/4) ≤ cost (Stress.rect P) d R (x*R) (y*R) := by
  obtain ⟨T,b⟩ := v
  obtain ⟨Y,H⟩ := (unpriced p a c).lists i k'
  have q := tendsto_pi_nhds.mp ((T.data r j l c i k').ordered H)
  have z := le_of_tendsto_of_tendsto_of_frequently (q 0) ((q _).const_mul (1+e)) b
  simpa only [cost,Stress.rect,box,one_mul] using range_log H u m z

def ThreeWidths (β w : ℕ → ℝ) (g : ℝ) (k : ℤ) (d : ℕ) (t e : ℝ) :=
  Thin β w g k (2*t) (1/2) (1/2) d e ∧ Thin β w g k (2*t) (1/2) 1 d e ∧
    Thin β w g k (2*t) 2 (1/2) d e

lemma ThreeWidths.guard (v : ThreeWidths β w g k d t e) (p : 0 < g)
    (a : Candidate g k P) (r : Profile β w g k P) (j : ∀ i, 0 < β i)
    (l : Tendsto β atTop (𝓝[>] 0)) (h : 0 < t) (u : 0 < d) (m : 0 ≤ e) :
    Guards (Stress.rect P) d t (d*e^2/4) := by
  have c : 0 < 2*t := by positivity
  have b : (0:ℝ) < 1/2 := by norm_num
  have z := v.1.lower p a r j l c b b u m
  have f := v.2.1.lower p a r j l c b one_pos u m
  have o := v.2.2.lower p a r j l c two_pos b u m
  simp only [one_mul,show 1/2*(2*t) = t by ring] at z f o
  exact ⟨z,f,o⟩

#print axioms Thin.lower
#print axioms ThreeWidths.guard

end YMCS.Five.Exterior.Slab.Band
