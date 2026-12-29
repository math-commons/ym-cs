import AngleRecovery
import PairedCenters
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

open YMCS.Ward Conversion
variable (p₀ : 0 < t)

def Faithful (D : Domain M) (r : ℝ) :=
  Set.InjOn (Link.angular r) D.carrier

include p₀ in
lemma faithful_near (D : Domain M) :
    ∃ E : Domain M, E.carrier ⊆ D.carrier ∧ Faithful E (t/2) := by
  let f := fun V : Field M =>
    lift (atField t (enter t (Link.angular (t/2) V)))
  let E : Domain M :=
    ⟨{V | V ∈ D.carrier ∧ f V = V},inter_mem D.near (enter_recovers p₀)⟩
  refine ⟨E,fun _ h => h.1,?_⟩
  intro V a U b e
  have w : f V = f U := by dsimp [f]; rw [e]
  exact a.2.symm.trans (w.trans b.2)

theorem compose_frames (v w : Frames M) (U : Field M) :
    rotate (v*w) U = rotate v (rotate w U) := by
  funext i
  simp only [rotate,Pi.mul_apply]
  group

variable {D₃ D₄ : Domain M} {v w y : RealAngles M}

theorem related_trans (a : Faithful D₃ r) (e : Related D₃ r u v)
    (f : Related D₃ r v w) : Related D₃ r u w := by
  obtain ⟨h,_,g,U,p,q,rfl,eq⟩ := e
  obtain ⟨_,k,g₁,U₁,p₁,q₁,eq₁,rfl⟩ := f
  have c := a p q₁ (eq.symm.trans eq₁)
  subst U
  exact ⟨h,k,g*g₁,U₁,p₁,by rwa [compose_frames],by rw [compose_frames],rfl⟩

theorem related_back (e : Related D₃ r u v) : Related D₃ r v u := by
  obtain ⟨h,k,g,U,p,q,rfl,rfl⟩ := e
  exact ⟨k,h,g⁻¹,rotate g U,q,by rwa [Slice.undo],by rw [Slice.undo],rfl⟩

theorem related_widen (a : D₃.carrier ⊆ D₄.carrier) (e : Related D₃ r u v) :
    Related D₄ r u v := by
  obtain ⟨h,k,g,U,p,q,rfl,rfl⟩ := e
  exact ⟨h,k,g,U,a p,a q,rfl,rfl⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
