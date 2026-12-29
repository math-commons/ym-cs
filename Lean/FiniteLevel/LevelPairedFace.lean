import LevelPairedTotal
/-!
# Transfer a canonical single-plaquette estimate to the actual signed exterior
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

abbrev FixedFaces (l : ℕ+) (k m : ℕ) (α r : ℝ) :=
  FixedDefect l (τ:=1) zero_lt_one (↑k) m α r

theorem from_faces (f : FixedFaces l k m α r) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, ∀ M : Shape, Tall m M →
      ∀ I : Laws M, Major I (observed l 1 k n β M) →
        outside r I ≤ (3*Forest.count M * exp (-(α*r/2*β))) *
          (origin l n M β (↑(2*k:ℕ))).mass := by
  obtain ⟨B,b,h⟩ := f
  filter_upwards [eventually_ge_atTop B] with β i
  intro n N tall J z
  have p : 0 ≤ β := zero_le_one.trans (b.trans i)
  obtain ⟨_,_,run⟩ := Forest.runs l (τ:=1) zero_lt_one (↑k) n N p
  have e := observed_identify run
  have v := (canonical_totals run).2.1.2
  rw [← major_mass,e.symm]
  rw [← e] at z
  refine (z.tail r).trans ((div_le_iff₀ v).mp (face_union hr.le
    (fun U => (norm_nonneg _).trans (z U)) (Forest.canonical l (τ:=1) zero_lt_one (↑k) n N β p).ip v ?_))
  intro u
  rw [at_face]
  exact (h β i p n N tall u).2

#print axioms from_faces

end YMCS.Level.PureGuard
