import StripCutWordRectAverage
import StripCutWordBandDiagnosis
/-! A fixed-physical-range spatially smeared gauge-invariant loop family with the full two-part finite transfer criterion. -/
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

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

open Bridge.Chart Reconstruct
variable {α L : ℕ → ℝ}

def smeared (A B a b r : ℕ) : Word A B 0 :=
  fun _ => spread (N := dim 1 A B) (0,0) a b r

theorem smeared_gauge (A B a b r m n : ℕ)
    (G : Site (dim (size 0 (m+1) (n+1)) A B) → SU)
    (U : Field (dim (size 0 (m+1) (n+1)) A B)) :
    (wordMask (smeared A B a b r) (smeared A B a b r) m n).f (changeField G U) =
    (wordMask (smeared A B a b r) (smeared A B a b r) m n).f U := by
  simp only [wordMask,positions,links_change]
  apply congrArg₂ (· * ·)
  all_goals
    apply prod_congr rfl
    intro i _
    exact spread_gauge (N := dim 1 A B) (0,0) a b r _ _

def thick (α : ℕ → ℝ) (R : ℝ) (L X Y S : ℕ → ℝ) :
    ListWords α R L (fun _ _ => 0) :=
  fun i l t => smeared (ticksAt α R (L l) t) (ticksAt α R (L l) t)
    (ticksAt α R (X i) t) (ticksAt α R (Y i) t) (ticksAt α R (S i) t)

theorem physical (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (X Y S : ℕ → ℝ) :
    let U := thick α R L X Y S
    ∃ ψ φ A, Original g k U (fun _ => 0) ψ φ A ∧
      (Excited A ↔ Band.Witness g k U (fun _ => 0) ψ φ) ∧
      (∀ m : ℝ, 0 < m → (Gap A m ↔ Band.Exclusion g k U (fun _ => 0) ψ φ (exp (-m)))) ∧
      ∀ i η κ, 0 ≤ η → Band.Persistent g k U (fun _ => 0) ψ φ i η κ →
        4*(η^2*κ) ≤ ‖center (origin A (i+1))‖^2 := by
  have w : ∀ _ : ℕ, Width α R (fun _ => 0) 0 := fun _ => by
    simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
  obtain ⟨ψ,φ,A,e,f,c,_,t⟩ := Band.diagnosis k p z q r a l
    (D := fun _ _ => 0) (H₀ := fun _ => 0) w (thick α R L X Y S)
  exact ⟨ψ,φ,A,e,f,c,t⟩

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
