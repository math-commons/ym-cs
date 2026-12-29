import PeakFlatWidth
/-!
# Small oscillation on a ball independent of the mesh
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

lemma fourth_small (hs : 0 < s) (hk : 0 ≤ K) (hb : 0 < b) :
    ∃ t r : ℝ, t ≤ s ∧ 0 < r ∧ 2*r ≤ t ∧
      2*(K*r) ≤ t*(b/2) ∧ 16*K*fourth t ≤ b/2 := by
  let v := b/(32*(K+1))
  have hv : 0 < v := by unfold v; positivity
  let t := min s (v^4)
  have ht : 0 < t := by unfold t; positivity
  let r := min (t/2) (t*b/(4*(K+1)))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨t,r,min_le_left _ _,hr,?_,?_,?_⟩
  · linarith only [show r ≤ t/2 from min_le_left _ _]
  · have z := (le_div_iff₀ (by positivity : 0 < 4*(K+1))).mp
      (show r ≤ t*b/(4*(K+1)) from min_le_right _ _)
    linarith only [z,hr]
  have u : fourth t ≤ v := by
    apply (pow_le_pow_iff_left₀ (fourth_nonneg _) hv.le (by norm_num : (4:ℕ) ≠ 0)).mp
    rw [fourth_pow ht.le]
    exact min_le_right _ _
  have z : fourth t * (32*(K+1)) ≤ b := (le_div_iff₀ (by positivity)).mp u
  linarith only [z,fourth_nonneg t]

def Regularity (w : Uniform M) (o : Site M) (h s K : ℝ) :=
  First w o h s K ∧ ∀ x, radius h o x ≤ s → Second w x h s K

theorem small_ball (hs : 0 < s) (hk : 0 ≤ K) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∀ h, 0 < h → h ≤ r →
    ∀ (M : Shape) (o : Site M) (w : Uniform M), Wide M h s → Regularity w o h s K →
      ∀ x, radius h o x ≤ r → ‖w x-w o‖ ≤ b := by
  obtain ⟨t,r,u,p,a,d,e⟩ := fourth_small hs hk hb
  have rs : r ≤ s := by linarith
  refine ⟨r,p,rs,?_⟩
  intro h hh hr M o w wide f x hit
  have e₀ := f.2 o (by rw [radius_base]; exact hs.le)
  have z := f.1.oscillation hk hh wide u hr a hit e₀ (f.2 x (hit.trans rs))
    (by positivity) d
  exact z.trans (by linarith only [e])

#print axioms small_ball

end YMCS.Peak.Lattice
