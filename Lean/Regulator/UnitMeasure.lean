import UnitNormalize
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

lemma Adjacent.from_one (e : ‖1-α‖ ≤ A) (t : A ≤ 1/2) : Adjacent (2*A) α 1 := by
  have b := norm_sub_norm_le (1:ℂ) α
  rw [norm_one] at b
  have c : α ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [norm_sub_rev] at e
  have k := Complex.norm_log_one_add_half_le_self (z := α-1) (e.trans t)
  rw [add_sub_cancel] at k
  exact ⟨Complex.log α,by linarith [norm_nonneg (α-1)],by rw [Complex.exp_log c,one_mul]⟩

lemma Adjacent.modulus (e : Adjacent A α β) (a : β ≠ 0) :
    |log ‖α‖ - log ‖β‖| ≤ A := by
  obtain ⟨w,g,u⟩ := e
  rw [u,norm_mul,log_mul (norm_ne_zero_iff.mpr a) (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),
    add_sub_cancel_left,Complex.norm_exp,log_exp]
  exact (Complex.abs_re_le_norm _).trans g

lemma Adjacent.restore (e : Adjacent A α (β/δ)) (a : Adjacent B (α*ζ) 1) (p : δ ≠ 0) :
    Adjacent (A+B) (β*ζ) δ := by
  obtain ⟨v,h,q⟩ := e.rev
  obtain ⟨w,b,g⟩ := a
  exact ⟨v+w,(norm_add_le ..).trans (add_le_add h b),by
    rw [(div_eq_iff p).mp q,Complex.exp_add,show Complex.exp w = α*ζ by rw [g,one_mul]]
    ring⟩

def normalizedIntegral (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape) (α : ℂ) :=
  normalizedCenter l k F n α ^ volumeNat M * periodicZ p γ D F n M

lemma Succeeds.measure (a : Succeeds p γ D F n M x) (u : Across p γ D σ T₀ F n .signed α)
    (f : 0 < F) (b : T₀ ≤ T) (v : F ≤ exp (2*σ*T)) (s : SideFloor 1 T M) (g : 5 ≤ x) :
    Adjacent (Forest.count M*exp (-(σ*T)) + 4*exp (-(4*x)))
      (normalizedIntegral p γ D F n M α) (Complex.exp (excess l k F n M : ℂ)) := by
  obtain ⟨_,_,_,J,_,_,y,_,c,_⟩ := a
  have t : 2*exp (-(4*x)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (4*x),g]
  exact ((u.normal f b v y s).restore (Adjacent.from_one c t)
    (Complex.exp_ne_zero _)).weaken (le_of_eq (by ring))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
