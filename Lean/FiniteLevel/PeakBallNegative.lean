import PeakBallUniform
/-!
# Uniform negative sine test at the maximizing face under linear control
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
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}

theorem elliptic_instability (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    ∃ (R : ℝ) (N : ℕ) (t₀ h₀ : ℝ), 0 < R ∧ 0 < N ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < h₀ ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ h, 0 < h → h ≤ t^3 → h ≤ h₀ →
    ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis),
      Wide M h (max 1 R) → Cap U h → LinkCap U h b → Attains U h o i →
      ∀ (α : Type) (T : α → (Axis → Uniform M) → Uniform M),
      Elliptic T h E → (∀ j, Row (T j) h K) → Residual T (dual U h) o h 123 G →
      Quad (radius h o) h R (4*geo R N) c (dual U h) →
      ∃ n, Width U h t n ∧ ∀ W : Axis → Uniform M,
        Spread (direct U) (dual U h) W q → (∀ j, ‖W j‖ ≤ l) →
        Force U h W (radius h o) (2*geo R N+16*t) t →
        Negative U h t m (probe o h R N (trial U h n)) := by
  obtain ⟨R,N,t₀,h₀,rp,np,tp,small,hp,f⟩ := raw_instability zero_lt_one
    (gain_pos (interiorCost_pos he hk hg)) hb hc hm hq hl
  refine ⟨R,N,t₀,h₀,rp,np,tp,small,hp,?_⟩
  intro t ht a h hh low z M U o i wide u link peak α T d rows eqs
  have size (j : Axis) (x : Site M) : ‖dual U h j x‖ ≤ 1 :=
    (norm_le_pi_norm _ _).trans (u.dual_le hh j)
  exact f t ht a h hh low z M U o i wide u link peak
    (d.regularity rows hh he hk hg size eqs i)

#print axioms elliptic_instability

end YMCS.Peak.Lattice
