import PeakBallLocal
/-!
# A constant coefficient local force controls raw oscillation uniformly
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

lemma radius_triangle (hh : 0 < h) (o x y : Site M) :
    radius h o y ≤ radius h o x + radius h x y := by
  unfold radius
  rw [← add_mul,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_right _ hh.le
  refine Nat.cast_le.mpr (Finset.sup_le fun i _ => ?_)
  rw [show y i-o i = x i-o i+(y i-x i) by abel]
  exact ((ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)).trans
    (Nat.add_le_add (distSteps_le o x i) (distSteps_le x y i))

omit [Fintype α] in
theorem Elliptic.regularity (op₀ : Elliptic T₀ h E) (rows : ∀ i, Row (T₀ i) h K)
    (hh : 0 < h) (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (size : ∀ i x, ‖F i x‖ ≤ 1) (eqs : Residual T₀ F o h 123 G) (i : Axis) :
    Regularity (F i) o h 1 (gain (interiorCost E K G)) := by
  refine regular_of_interior hh zero_lt_one le_rfl (interiorCost_pos he hk hg) ?_ i
  intro x hx
  refine op₀.interior rows hh he hk hg size ?_
  intro j y hy
  exact eqs j y ((radius_triangle hh o x y).trans (by linarith))

theorem elliptic_peak (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G) (hb : 0 ≤ b) :
    ∃ r t₀ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < t₀ ∧
      ∀ h t, 0 < h → h ≤ 1/2 → h ≤ r → 0 < t → t ≤ t₀ →
      ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis) (n : ℕ),
        Cap U h → LinkCap U h b → Wide M h 1 → Attains U h o i →
        ∀ (α : Type) (T : α → (Axis → Uniform M) → Uniform M),
        Elliptic T h E → (∀ j, Row (T j) h K) → Residual T (dual U h) o h 123 G →
        Width U h t n → PeakOn (zone (radius h o) r) (trial U h n i) := by
  obtain ⟨r,t₀,rp,a,tp,f⟩ := persistent zero_lt_one
    (gain_pos (interiorCost_pos he hk hg)) hb
  refine ⟨r,t₀,rp,a,tp,?_⟩
  intro h t hh h₀ hr ht t₁ M U o i n u link wide peak α T d rows eqs
  have size (j : Axis) (x : Site M) : ‖dual U h j x‖ ≤ 1 :=
    (norm_le_pi_norm _ _).trans (u.dual_le hh j)
  exact f h t hh h₀ hr ht t₁ M U o i n u link wide peak
    (d.regularity rows hh he hk hg size eqs i)

#print axioms Elliptic.regularity
#print axioms elliptic_peak

end YMCS.Peak.Lattice
