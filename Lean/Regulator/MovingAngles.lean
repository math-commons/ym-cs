import FreeMotion
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


namespace Fermion
variable (X : Frame.Motion l M) {s₀ ε : ℝ} (hs : 0 ≤ s₀)
  (g : Rows (markAt l M) (Conversion.mix l M) hs ε X) (hb : 0 < b)
  (hz : 0 ≤ ε) (sm : ε ≤ b)
  (v : Value (Letter l M →₀ ℕ)) (y : Space2 l M)
  (ey : ∀ j, evaluate v (X j) = (y j.1 j.2:ℂ))

variable {F₀ : Axis → Series Axis} (d : ScoreRows.Recipe (σ/2) b F₀)
  (v₀ : Space2 l M) (hp : 0 < σ)
  (a : ∀ e, WilsonFree.edge σ (startAngles σ y e) = rawPoint y e)

include g hb hz sm d ey in
theorem read_angles :
    WilsonFree.Reads (angles b F₀ X) v (startAngles σ y) ∧
    ∀ e, WilsonFree.edge σ (startAngles σ y e) = rawPoint y e := by
  have a := read_coords X hs g hb hz sm v y ey
  have k (e) := read_one hs d _ _ _ (unit_coords X hs g hb hz sm e) v _ (a.2 e)
  have q (e) : b • (b⁻¹ • fill y) e = fill y e := smul_inv_smul₀ hb.ne' _
  have f (e i) : evaluate v (angles b F₀ X e i) = (startAngles σ y e i:ℂ) := by
    have g := (k e).2.1 i
    rw [q] at g
    rw [angles,map_smul,g,Complex.real_smul,startAngles,Pi.smul_apply,
      smul_eq_mul,Complex.ofReal_mul]
  refine ⟨⟨?_,f⟩,?_⟩
  · intro e i
    have x := (contract v _).trans ((boundNorm _ _).trans (half_angles X hs g hb hz sm d e i))
    change ‖evaluate v (angles b F₀ X e i)‖ ≤ 1/2 at x
    rw [f,Complex.norm_real,Real.norm_eq_abs] at x
    linarith
  intro e
  have w := (k e).2.2
  rw [q] at w
  change Angular.put (σ • startAngles σ y e) = link (fill y e)
  rw [startAngles,smul_smul,mul_one_div]
  exact w

include hp in
lemma undo (w : Angular.R) : WilsonFree.edge σ (σ⁻¹ • w) = Angular.put w := by
  change Angular.put (σ • σ⁻¹ • w) = Angular.put w
  rw [smul_inv_smul₀ hp.ne']

include a in
lemma still : WilsonFree.moved σ (startAngles σ y) 0 = rawPoint y := by
  funext e
  rw [WilsonFree.moved,a]
  change Angular.put (σ • (0:Angular.R)) * _ = _
  rw [smul_zero,Angular.put_zero,one_mul]

include hp a in
theorem displaced :
    WilsonFree.moved σ (startAngles σ y) (σ⁻¹ • fill v₀) =
      displace l M (rawPoint y) v₀.ofLp := by
  funext e
  rw [WilsonFree.moved,a,Pi.smul_apply,undo hp,fill,displace]
  split
  · rw [Angular.put_zero,one_mul]
  rfl
end Fermion
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
