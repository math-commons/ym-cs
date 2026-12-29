import LevelTiltThermal
import LevelVarySigned
/-!
# Use only the local log tests at the positive and bare steps of each recorded history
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}
variable {σ E : ℝ} {j m : ℕ} {g : Grid D θ k l.val} {S : Shape3}
variable {X : ℕ → Record} {P : Plan l 1} {i b₀ : ℕ} {J ρ u₀ z : ℝ}

def LocalLog (p₀ : PhaseConstants) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ)
    (x y : Record) :=
  ∀ {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate i P.t β A G)}
      {W : Comparison.Window l M},
      KernelAt P i G F B E → Physical E W (P.q/2) (√(β/l.val))⁻¹ δ →
      Fits (trimTube W h) p w a → Guards (trimTube W h) a s r →
      Back (trimTube W h) h d → ∀ ht : 0 < β/l.val,
      x = ⟨fine l M,β,I⟩ → y = ⟨M,β/l.val,I.out (trimTube W h).cut ht.le⟩ →
      Nonempty (LogTest p₀ k (trimTube W h) I s (β/l.val))


def LocalLogs (p₀ : PhaseConstants) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → LocalLog p₀ k P a h s δ p w r d i (X i) (X (i+1))

theorem Recorded.phases {Y : Laws (site g.scheme S j)}
    (rec₀ : Recorded P a h s δ p w r d n (site g.scheme S j) (betaAt g.scheme j) k Y X)
    (funded : p₀.Funded k g.scheme s σ d) (hs : 0 < s) (sz : faces S ≤ 648)
    (test : LocalLogs p₀ k P a h s δ p w r d n X) :
    Phases P a h s δ p w r σ d n X := by
  have last : AtMesh g.scheme S j (X n) := by rw [rec₀.2.1]; exact ⟨rfl,rfl⟩
  intro i hi M β I A G F B E W core input fit guard back pos x y
  obtain ⟨z₀⟩ := test i hi B (F:=F) core input fit guard back pos x y
  have inv := rec₀.admitted hi.le
  rw [x] at inv
  refine z₀.phase hs inv ?_ _
  unfold clockAt
  rw [y]
  have at₀ := rec₀.2.2.mesh (S:=g.scheme) rfl last hi
  rw [y] at at₀
  change p₀.Fits k M s (β/l.val) (σ * (β/l.val) / (l.val:ℝ)^d / 2)
  obtain ⟨m₁,b₁⟩ := at₀
  change M = _ at m₁
  change β / (l.val:ℝ) = _ at b₁
  rw [m₁,b₁]
  exact funded S sz _

#print axioms Recorded.phases

end YMCS.Level.PureGuard
