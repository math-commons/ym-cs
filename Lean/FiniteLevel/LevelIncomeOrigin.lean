import LevelIncomeRead
/-!
# Uniform microscopic angular phase rows with price linear in the level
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace SignedInput
open Orbit
variable {ρ : ℝ} {G : Dens M} {I : Laws M} {c : ℂ}
  {A : Field M → ℝ} {k : ℕ} {ht : 0 < t}
def Rows (I : Laws M) (ht : 0 < t) (J ρ h : ℝ) (k : ℕ) :=
  ∃ G, pays ht.le (J*k) G ∧ PhaseRows I G ρ h

theorem ledger {w : Continuation.Ledger} (v : HasLog w A I) (ht : 0 < t)
    (hy : 0 < ρ) (sub : h ≤ ρ) (rate : t ≤ w.r) (rad : ρ ≤ w.ρ) (cost : w.K ≤ J*k) :
    Rows I ht J ρ h k := by
  let w' : Continuation.Ledger := ⟨ρ,hy,t,ht,J*k,w.nn.trans cost⟩
  obtain ⟨c,G,p,rep⟩ := v.restrict (v:=w') ⟨rad,rate,cost⟩ .signed
  exact ⟨G,p,read hy sub rep⟩

theorem origin :
    ∃ t₀ ρ₀ J₀ : ℝ, 0 < t₀ ∧ 0 < ρ₀ ∧ 0 ≤ J₀ ∧
      ∀ {M : Shape} {t ρ J h : ℝ} (ht : 0 < t), t ≤ t₀ → 0 < ρ → ρ ≤ ρ₀ →
      h ≤ ρ → J₀ ≤ J → ∀ (β : ℝ) (k : ℕ),
        Rows (Laws.start M β k) ht J ρ h k := by
  obtain ⟨r,K,σ,p,_,δ⟩ := WilsonFree.choose_disk (one_pos : (0:ℝ) < 1)
  obtain ⟨b,hb,T,recipe⟩ := ScoreRows.recipe p
  let J₀ := 16 * WilsonFree.size r K σ
  have pos := WilsonFree.size_nn δ
  have nn : 0 ≤ J₀ := by unfold J₀; positivity
  refine ⟨r,b,J₀,δ.data.pos,hb,nn,?_⟩
  intro M t ρ J h ht hr hy rad sub cost β k
  have v := start_three M k β δ recipe
  let w : Continuation.Ledger := ⟨b,hb,r,δ.data.pos,J₀*k,mul_nonneg nn (by positivity)⟩
  have q : levelCost r K σ (k:ℤ) + levelCost r K σ (-(k:ℤ)) = J₀*k := by
    simp only [levelCost,Int.natAbs_neg,Int.natAbs_natCast,J₀]
    ring
  rw [q] at v
  exact ledger (w:=w) (A:=fun U => β * energy U) v ht hy sub hr rad
    (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _))

#print axioms ledger
#print axioms origin

end SignedInput

end YMCS.Level.PureGuard
