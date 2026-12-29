import PeakBallBounce
/-!
# Peak survival from coupled local gradient estimates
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
variable {z D₀ : ℝ} {u : Uniform M}

theorem regular_of_interior (hh : 0 < h) (hs : 0 < s) (hi : s ≤ 1)
    (hk : 0 ≤ K) (f : ∀ x, radius h o x ≤ s → Interior F x h K) (i : Axis) :
    Regularity (F i) o h s (gain K) :=
  ⟨(f o (by rw [radius_base]; exact hs.le)).first hh hk hi,
    fun x hx => (f x hx).second hh hk hi⟩

theorem interior_peak (hs : 0 < s) (hi : s ≤ 1) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    ∃ r t₀ : ℝ, 0 < r ∧ r ≤ s ∧ 0 < t₀ ∧
      ∀ h t, 0 < h → h ≤ 1/2 → h ≤ r → 0 < t → t ≤ t₀ →
      ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis) (n : ℕ),
        Cap U h → LinkCap U h G → Wide M h s → Attains U h o i →
        (∀ x, radius h o x ≤ s → Interior (dual U h) x h K) → Width U h t n →
        PeakOn (zone (radius h o) r) (trial U h n i) := by
  obtain ⟨r,t₀,a,b,c,f⟩ := persistent hs (gain_pos hk) hg
  refine ⟨r,t₀,a,b,c,?_⟩
  intro h t hh low hr ht t₁ M U o i n u link wide peak g
  exact f h t hh low hr ht t₁ M U o i n u link wide peak
    (regular_of_interior hh hs hi hk g i)

#print axioms regular_of_interior
#print axioms interior_peak

end YMCS.Peak.Lattice
