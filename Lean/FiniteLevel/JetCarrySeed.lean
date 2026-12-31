import JetCarryHistory
/-!
# Geometry and microscopic input for induction over genuine ladders
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

/-- Coordinates X are fixed in fractions of the period. R is the
period in units in which the inverse coupling measures the mesh. -/
structure Plan (r : Rule p) (X : Locations 2) (z R : ℝ) where
  hz : 0 < z
  small : z ≤ 1
  size : ℕ
  inside : Inner p size
  gap : ∀ {M : Shape} {β : ℝ}, 0 < β →
    (∀ i, (((Cells.fine l M) i).val:ℝ) = R*β) → Forest.Tall size (Cells.fine l M) →
    3*r.c*(z*(β/l.val)) ≤ (rateOut p.s₂ - p.s₂.r) *
      dist (scaledSite l (address (Cells.fine l M) X 1)) (scaledSite l (address (Cells.fine l M) X 0))

/-- A located pair at the starting coupling, with exact centering
in the original signed law (the front bound suffices). -/
def Seed (r : Rule p) (X : Locations 2) (z ρ : ℝ) (n : ℕ) (M : Shape) (F : ℝ)
    (s : Sample) (initial : Frame r X z → Prop) : Prop :=
  ∀ N : Shape, (∀ i, (N i).val = l.val^n * (M i).val) →
    ∀ Y : Field N → ℝ, ∃ d : State r X z Y (F * (l.val:ℝ)^n),
      d.sample (Laws.start N (F*(l.val:ℝ)^n) k) = s ∧
      Front ρ (Laws.start N (F*(l.val:ℝ)^n) k) d ∧ OddState d ∧ initial d.frame

lemma Seed.down (v : Seed r X z ρ (n+1) M (β/l.val) s initial) :
    Seed r X z ρ n (Cells.fine l M) β s initial := by
  have eq : β / l.val * (l.val:ℝ)^(n+1) = β * (l.val:ℝ)^n := by
    rw [pow_succ]
    field_simp
  intro N f Y
  have h := v N (fun i => by rw [f,pow_succ,mul_assoc]; rfl) Y
  rw [eq] at h
  exact h

lemma side_down (side : ∀ i, ((M i).val:ℝ) = R*(β/l.val)) :
    ∀ i, (((Cells.fine l M) i).val:ℝ) = R*β := by
  intro i
  change ((l.val*(M i).val:ℕ):ℝ) = _
  rw [Nat.cast_mul,side]
  field_simp

lemma rate_down (h : 2 ≤ l.val) (t : 0 < β) : 2*(β/l.val) ≤ β := by
  have v : (2:ℝ) ≤ l.val := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ β/l.val)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

#print axioms Seed.down
#print axioms side_down
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
