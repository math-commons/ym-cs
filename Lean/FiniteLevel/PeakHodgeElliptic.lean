import PeakHodgeColumn
/-!
# Positivity on exact fields suffices for the frozen linear estimate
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
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}

abbrev Channels := Option (Axis × Axis)
def frozen (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) :
    Channels → (Axis → Uniform M) → Uniform M
  | none, V => channel V
  | some (i,j), V => flatCurl (P V) i j

lemma ellipticCost_pos (hc : 0 < c) (hk : 0 ≤ K) : 0 ≤ ellipticCost c K := by
  unfold ellipticCost
  positivity

theorem Coefficients.elliptic (f : Coefficients P h K) (hh : 0 < h)
    (pos : PositiveExact P h c) (hc : 0 < c) (hk : 0 ≤ K) :
    Elliptic (frozen P) h (ellipticCost c K) := by
  intro F b hb e j i
  obtain ⟨k,_,z⟩ := exists_max_image univ (fun a => whole h (corrected i F a)) univ_nonempty
  have d : whole h (channel F) ≤ b := e none
  have a (u : Axis) : whole h (flatCurl (P F) i u) ≤ b := e (some (i,u))
  have p := f.column hh pos hc hk i d a (fun j => z j (mem_univ _)) k
  have y := column_price hc hk hb p
  change whole h (delta i (F j)) ≤ _
  rw [← deltaStar_norm]
  exact (correct_cost _ _ _ _).trans ((add_le_add (z j (mem_univ _)) d).trans y)

#print axioms Coefficients.elliptic

end YMCS.Peak.Lattice
