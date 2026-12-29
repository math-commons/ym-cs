import SupplyInteraction
import CommonFeed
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

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)

structure Level where
  grid : Shape
  coupling : ℝ
  cov : Schur.Cov grid
  action : Field grid → ℝ
  rows : Dens grid

def Level.wilson (v : Level) :=
  0 < v.coupling ∧ v.cov = Schur.wilson v.grid ∧
    v.action = fun U => v.coupling * Torus.energy U

def Level.reached (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t : ℝ) (n : ℕ) (v : Level) :=
  Route l τ h ha D K R D₀ δ J₀ ρ t n v.grid v.coupling v.cov v.action v.rows

inductive Next (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t : ℝ) : Level → Level → Prop where
  | integrate {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {V : Dens M} (B : Branch l M β τ A)
      (step : Realized B h ha D K R D₀ δ J₀ ρ t G V) :
      Next l τ h ha D K R D₀ δ J₀ ρ t ⟨fine l M,β,C,A,G⟩
        ⟨M,β/l.val,Schur.step l M τ C,B.output,V⟩

def Prefix (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t : ℝ) (N : ℕ) (v : ℕ → Level) :=
  (v 0).wilson ∧
  (∀ i ≤ N, Level.reached l τ h ha D K R D₀ δ J₀ ρ t i (v i)) ∧
  ∀ i < N, Next l τ h ha D K R D₀ δ J₀ ρ t (v i) (v (i+1))

theorem index {C : Schur.Cov M} {F : Field M → ℝ} {G : Dens M}
    (path : Route l τ h ha D K R D₀ δ J₀ ρ t N M β C F G) :
    ∃ v, Prefix l τ h ha D K R D₀ δ J₀ ρ t N v ∧ v N = ⟨M,β,C,F,G⟩ := by
  induction path with
  | @first M β p V c =>
    refine ⟨fun _ => ⟨M,β,Schur.wilson M,fun U => β * Torus.energy U,V⟩,⟨⟨p,rfl,rfl⟩,?_,fun i j => by omega⟩,rfl⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact .first _ p c
  | @next M β C A n G V past B step ok v ih =>
    obtain ⟨w,⟨a,b,c⟩,e⟩ := ih
    let Z : Level := ⟨M,β/l.val,Schur.step l M τ C,B.output,V⟩
    let f := fun i => if i ≤ n then w i else Z
    have t₁ (i) (h : i ≤ n) : f i = w i := if_pos h
    have t₂ : f (n+1) = Z := if_neg (by omega)
    refine ⟨f,⟨by rw [t₁ 0 (by omega)]; exact a,?_,?_⟩,t₂⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|u
      · rw [t₂]
        exact .next past B step ok v
      · rw [t₁ _ (by omega)]
        exact b i (by omega)
    · intro i hi
      rw [t₁ _ (by omega)]
      by_cases l : i = n
      · subst i
        rw [t₂,e]
        exact .integrate B step
      · rw [t₁ _ (by omega)]
        exact c i (by omega)

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
