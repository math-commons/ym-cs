import LevelPairedAbsolute
/-!
# Uniform control all the way down to one sufficiently fine fixed observation mesh
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {V c B : ℝ} {j : ℕ}

def StopControl (l : ℕ+) (k : ℕ) (s r : ℝ) (S : Schedule) :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => decay c (betaAt S j)) atTop (𝓝 0) ∧
    ∀ᶠ j : ℕ in atTop, ∀ R, faces R ≤ 648 → ∀ n : ℕ,
      let M := site S R j
      let β := betaAt S j
      ∀ {P : Plan l 1} {a δ p w : ℝ} {C : Schur.Cov M} {A : Field M → ℝ}
        {G : Dens M} {I : Laws M} {b d : ℝ},
        History P a δ p w s r (↑k) n M β C A G I b d →
          b + d ≤ decay c β * (origin l n M β k).mass ∧
          outside r I ≤ decay (2*c) β * (origin l n M β k).mass ∧
          ‖asDensity (exactLaw l S R k j n) - asDensity (capLaw s I)‖ ≤
            decay c β * (origin l n M β k).mass ∧
          ‖asDensity (exactLaw l S R k j n) - asDensity I‖ ≤
            2 * decay c β * (origin l n M β k).mass

theorem late_mesh (g : Grid D θ k l.val) (m : ℕ) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ R, faces R ≤ 648 →
      MeshBound m (648*(π*θ)^3) B (site g.scheme R j) (betaAt g.scheme j) := by
  have h : Tendsto (fun j : ℕ => l.val^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt g.dil
  filter_upwards [h.eventually (eventually_ge_atTop m),
    (growing g).eventually (eventually_ge_atTop B)] with j x y
  intro R z
  refine ⟨?_,?_,y⟩
  · have f : m ≤ g.scheme.count j := x.trans (Nat.le_mul_of_pos_left _
      (lt_of_lt_of_le (by decide) g.scheme.many))
    have a (n : ℕ) : m ≤ (g.scheme.side j n).val := f.trans (Nat.le_mul_of_pos_left _
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
    intro i
    fin_cases i <;> exact a _
  · rw [← count_link,show (Fintype.card (Site (site g.scheme R j) × Axis):ℝ) =
      faces R * (g.scheme.count j:ℝ)^3 from face_count _ _ _,mul_assoc (648:ℝ),← mul_pow]
    have d := (count_bound g.scheme j g.volume).trans (fraction g j)
    exact mul_le_mul z (pow_le_pow_left₀ (by positivity) d _) (by positivity) (by norm_num)

#print axioms late_mesh

end YMCS.Level.PureGuard
