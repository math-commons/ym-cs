import CellScan
import CellAlert
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}

variable {α δ : ℝ}

def both (s : ℝ) : ℝ × ℝ := (s,s)

lemma one_risk (a : X.good) (v : X.positive) (b : 1 ≤ B) (p : 0 < α)
    (d : 0 ≤ δ) (w : 0 ≤ A) (f : Test M)
    (t : ∀ e s, 0 ≤ s → probability X.e e s ≤ exp A * B^11 * exp (-(α*s*B)) ∧
      probability X.p e s ≤ exp A * B^11 * exp (-(α*s*B))) :
    chancesOf X (alert (allowance A α δ B) f) ≤ both (risk M δ B) + chancesOf X f :=
  ⟨joined f (fun U => (a U).left) X.ie v.1 b p d w (fun e s h => (t e s h).1) rfl,
    joined f (fun U => (a U).right) X.ip v.2 b p d w (fun e s h => (t e s h).2) rfl⟩

lemma settle (x : ℝ × ℝ) (u : 0 ≤ s) :
    both s + x ≤ both (2*s) + x :=
  add_le_add ⟨by dsimp [both]; linarith,by dsimp [both]; linarith⟩ le_rfl

lemma carry (x : ℝ × ℝ) (u : 2*t ≤ s) :
    both (2*t) + (both s + x) ≤ both (2*s) + x := by
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  constructor <;> simp only [both,Prod.fst_add,Prod.snd_add] <;> linarith
end
end YMCS.Torus.Vacuum.Forest
