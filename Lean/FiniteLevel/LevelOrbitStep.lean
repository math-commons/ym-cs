import LevelOrbitRoom
/-!
# One link phase estimate from the total gauge symmetry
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
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
def Represents (F : Field M → ℝ) (G : Dens M) (ρ d : ℝ) :=
  ∃ c : ℝ, ∀ V, Small d V → F V = c + (chartSum ρ G (Vacuum.coord V)).im

def costAt (ρ t : ℝ) := 2*(2/ρ)^2*Mixed.volume (t/2)

lemma costAt_nn (ρ : ℝ) (ht : 0 < t) : 0 ≤ costAt ρ t := by
  have b := Mixed.volume_nonneg (half_pos ht)
  unfold costAt
  positivity

theorem step {s₀ : ℝ} (margin : Margin r q (3*s₀)) (rad : Radius ρ h s₀)
    (live : Live I F (3*s₀)) (inv : Slice.Admitted I.a) (rep : Represents F G ρ (3*s₀))
    (hy : 0 < ρ) (ht : 0 < t) (hk : 0 ≤ K) (row : pays ht.le K G)
    (w : Small r W) (gw : Small (3*r) (rotate g W))
    (u : Small r U) (v : Small r V)
    (off : ∀ e : Site M × Axis, e.1 ≠ o → U e = V e)
    (b₁ : Local (rotate g U) o t b) (b₂ : Local (rotate g V) o t b) (hb : 0 ≤ b) :
    |F U - F V| ≤ costAt ρ t * b * K := by
  have sm {Z : Field M} (z : Small r Z) : Small (3*s₀) (rotate g Z) :=
    margin.turn w gw (small_mono z (by linarith only [margin.away,margin.pos]))
  have x := chart rad (sm u) (sm v) hy ht b₁ b₂ hb
    (fun e he => by simp only [rotate,off e he]) hk row
  obtain ⟨c,eq⟩ := rep
  have h₁ (p : Fin 4) (Z : Field M) (z : Small r Z) :
      F (rotate (halfSpin p*g) Z) =
        c + (chartSum ρ G (turnPoint (rotate g Z) p)).im := by
    rw [← Combined.Axial.rotate_both]
    exact eq _ (fun e => (spun _ p e).trans_lt (sm z e))
  have h₂ (p : Fin 4) : (chartSum ρ G (turnPoint (rotate g U) p) -
      chartSum ρ G (turnPoint (rotate g V) p)).im = F U - F V := by
    have x₀ : Small (3*r) (rotate (halfSpin p*g) W) := by
      rw [← Combined.Axial.rotate_both]
      exact fun e => (spun _ p e).trans_lt (gw e)
    have j := margin.increment live inv w x₀ u v
    rw [h₁ p _ u,h₁ p _ v] at j
    rw [Complex.sub_im]
    linarith only [j]
  have j := (Complex.abs_im_le_norm _).trans x
  rw [Complex.im_sum] at j
  simp only [h₂,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at j
  unfold costAt
  linarith only [j]

#print axioms step

end Orbit

end YMCS.Level.PureGuard
