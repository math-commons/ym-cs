import PeakFlatHeight
/-!
# A persistent peak on a mesh-independent ball from the two energy estimates
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

theorem persistent (hs : 0 < s) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    ∃ r t₀ : ℝ, 0 < r ∧ r ≤ s ∧ 0 < t₀ ∧
      ∀ h t, 0 < h → h ≤ 1/2 → h ≤ r → 0 < t → t ≤ t₀ →
      ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis) (n : ℕ),
        Cap U h → LinkCap U h G → Wide M h s → Attains U h o i →
        Regularity (dual U h i) o h s K → Width U h t n →
        PeakOn (zone (radius h o) r) (trial U h n i) := by
  obtain ⟨a,p,as₀,ball⟩ := small_ball hs hk (by norm_num : (0:ℝ) < 1/8)
  refine ⟨a/2,min (a/28) (1/(224*(G+1))),by positivity,by linarith,by positivity,?_⟩
  intro h t hh h₀ ha ht b M U o i n u f wide peak e z
  have d := (le_div_iff₀ (by positivity : 0 < 224*(G+1))).mp (b.trans (min_le_right _ _))
  have osc := ball h hh (by linarith only [ha,p]) M o (dual U h i) wide e
  refine z.kept hh hg u f (peak.height hh h₀) (by linarith only [d,ht]) ?_
  intro x hit
  exact osc x (by linarith only [hit,b.trans (min_le_left _ _)])

#print axioms persistent

end YMCS.Peak.Lattice
