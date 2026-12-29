import LevelStationPart
/-!
# An absolute open region for linear sources growing like the ball radius
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
open Slice Forest Comparison.Window Angular
variable {l : ℕ+} {M : Shape} {a b : Free l M → Colour.Triple}
    (U : Blocks (Free l M) α r) (p : Small a b r C η)
    {P : Modes l M → ℂ} {z c : ℂ}
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

def empty (ι : Type) [Fintype ι] (r : ℝ) : Blocks ι Empty r where
  S := fun a => nomatch a
  some := fun a => nomatch a
  B := fun a => nomatch a
  nn := fun a => nomatch a
  f := fun a => nomatch a
  reg := fun a => nomatch a
  dep := fun a => nomatch a
  quad := fun a => nomatch a

theorem allowance : ∃ C η : ℝ, Bounded Colour.Triple C ∧ 0 < η ∧
    C*η ≤ 1/2 ∧ 4*price C η ≤ 1/2097152 := by
  obtain ⟨C,h⟩ := Cut.bound Colour.Triple
  have k := h.1
  let η := (1/2097152)/(48+6*C)
  have f : 0 < 48+6*C := by linarith
  have n : 0 < η := div_pos (by norm_num) f
  have e : η*(48+6*C) = 1/2097152 := div_mul_cancel₀ _ f.ne'
  refine ⟨C,η,h,n,by linarith,?_⟩
  unfold price
  linarith

theorem linear : ∃ η : ℝ, 0 < η ∧
    ∀ (r : ℝ), 0 < r → ∀ {a b : Free l M → Colour.Triple},
    (∀ i, Cut.size (a i) (b i) ≤ η*r) →
    ∀ {P : Modes l M → ℂ} {z c : ℂ}, (∀ x ∈ balls l M r,
      YMCS.SignedCover.TiltDisk.rotate z (P x) = c + field (source a b) (realIn x)) →
    CubeTest.part ν r P z ≠ 0 := by
  obtain ⟨C,η,h,k,d,e⟩ := allowance
  refine ⟨η,k,?_⟩
  intro r hr a b hh P z c log
  apply part (empty _ r) ν (c:=c) hr (show Small a b r C η from ⟨h,k.le,d,hh⟩)
  · intro i
    simp only [row,sum_of_isEmpty]
    linarith
  intro x hx
  simp [log x hx,mass]

#print axioms allowance
#print axioms linear

end Station

end YMCS.Level.PureGuard
