import StripAlternative
/-! The two sufficient strip estimates share one local decay argument. A bounded family need only have uniformly bounded column norms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

def Control (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) :=
  UniformColumns P ∨ (Series S L P μ h ∧ Fourth S L P μ h)

theorem Control.transfer (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h g) :
    Transfer (fun n => entry (P n) (states S L n) μ h (L n))
      (fun n => shifted (states S L n) μ) d (fun n => width (pref d) μ (L n))
      (μ/2) (corr S L P μ h) (rejected S L P μ h d) g := by
  rcases c with b|⟨a,v⟩
  · exact assembly r l (b.series l S r.speed h) (b.drops l S r h) w
  exact assembly r l a (v.drops l r a) w

def Decays (g : ℝ → ℝ) (m : ℝ) :=
  ∀ B : ℝ, Tendsto g atTop (𝓝 B) → ∀ s : ℝ, 0 ≤ s → g s - B ≤ exp (-s*m)*g 0

theorem Control.decays (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h g) : Decays g (μ/2) :=
  fun _ u _ p => (c.transfer l r w).decay u p

theorem common_decay (a : Result F r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries)
      (h : ℝ) (g : ℝ → ℝ), Tendsto L atTop atTop → Control S L P μ h →
        Plane S L P μ h g → Decays g (μ/2) := by
  obtain ⟨_,_,μ,_,q⟩ := get_rates a
  exact ⟨μ,q.speed,fun _ _ _ _ _ l c w => c.decays l q w⟩

end Strip

end Exterior
end YMCS.Five
end
