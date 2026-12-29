import PeakLocalUnstable
/-!
# Uniform finite lattice test with constants chosen before the mesh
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

theorem instability (hs : 0 < s) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    ∃ (R : ℝ) (N : ℕ) (t₀ : ℝ), s ≤ R ∧ 0 < N ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ h, 0 < h → h ≤ t^3 → 6*h ≤ s →
    ∀ (M : Shape) (U : Field M) (o : Site M), Wide M h R → Cap U h →
      Quad (radius h o) h R (4*geo R N) c (dual U h) →
      ∃ n, Width U h t n ∧ ∀ W : Axis → Uniform M,
        Spread (direct U) (dual U h) W q → (∀ i, ‖W i‖ ≤ l) →
        Force U h W (radius h o) (2*geo R N+16*t) t →
        (∃ i, PeakOn (zone (radius h o) s) (trial U h n i)) →
        Negative U h t m (probe o h R N (trial U h n)) := by
  obtain ⟨R,N,t₀,r,r₀,large,hn,p,d,e⟩ := choose_geometry hs m q l c
  refine ⟨R,N,t₀,r,hn,p,d,?_⟩
  intro t ht b h hh low a M U o wide u g
  have small := b.trans d
  have z : Scales h t s R c N :=
    ⟨hh,ht,a,r,by linarith only [small,r₀],hc,large,hn⟩
  exact u.negative z small low wide hm hq hl g (e t ht b)

#print axioms instability

end YMCS.Peak.Lattice
