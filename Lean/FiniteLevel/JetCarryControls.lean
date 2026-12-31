import JetCarryCaps
/-!
# Uniform controls in the variables of the cluster history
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
open YMCS.Curvature.Scales


namespace Rule
variable (r : Rule p) {z : ℝ}
variable {ρ m T : ℝ}

def U (ρ m : ℝ) := r.mixedCap*(l.val:ℝ)^4 + (r.lead ρ m*(l.val:ℝ)^4)^2
def terminal (ρ m T : ℝ) := (r.lead ρ m * T^4)^2

lemma U_pos (ρ m : ℝ) : 0 < r.U ρ m := by
  have := r.mixedCap_pos
  unfold U
  positivity

def controls (hρ : 0 < ρ) (hm : 0 ≤ m) (hT : 0 ≤ T) : Cluster.Controls where
  c := r.c
  K := r.K
  δ := p.ε
  B := r.budget
  U := r.U ρ m
  η := exponent l ρ
  m := 8
  F := T
  P := r.terminal ρ m T
  M := m
  hc := r.decay
  hd := p.room.scale
  hb := r.budget_pos.le
  hu := (r.U_pos _ _).le
  he := exponent_pos l hρ
  hf := hT
  hp := sq_nonneg _
  hm := hm

lemma stop_bound (h : 0 ≤ z) (u : z ≤ 1) (f : 0 ≤ F) (t : F ≤ T) :
    (r.lead ρ m * units z F)^2 ≤ r.terminal ρ m T * z^3 := by
  have e := pow_le_pow_left₀ f t 8
  have q : z^6 ≤ z^3 := pow_le_pow_of_le_one h u (by decide)
  calc
    _ = (r.lead ρ m)^2 * F^8 * z^6 := by unfold units; ring
    _ ≤ (r.lead ρ m)^2 * T^8 * z^3 := by gcongr
    _ = _ := by unfold terminal; ring

lemma cap_units (h : 0 ≤ z) (t : 1 ≤ β/l.val) (u : z*(β/l.val) ≤ 1) :
    r.bound ρ m z β ≤ r.U ρ m * (β/l.val)^8 * (z*(β/l.val))^3 := by
  have f := zero_lt_one.trans_le t
  have a := pow_le_pow_right₀ t (by decide : 2 ≤ 8)
  have e := le_self_pow₀ t (by decide : 8 ≠ 0)
  have v : (z*(β/l.val))^6 ≤ (z*(β/l.val))^3 :=
    pow_le_pow_of_le_one (by positivity) u (by decide)
  have j := r.mixedCap_pos
  rw [bound,units_scale l z β,U,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · unfold units
    rw [← mul_assoc r.mixedCap,← mul_assoc]
    gcongr
  calc
    _ = (r.lead ρ m*(l.val:ℝ)^4)^2 * (β/l.val)^2 * (z*(β/l.val))^6 := by
      unfold units
      ring
    _ ≤ _ := by gcongr

lemma cap_all (h : 0 ≤ z) (u : z ≤ 1) (t : 1 ≤ β/l.val) :
    r.bound ρ m z β ≤ r.U ρ m * (β/l.val)^8 := by
  have f := zero_lt_one.trans_le t
  have j := r.mixedCap_pos
  have e := pow_le_pow_right₀ t (by decide : 4 ≤ 8)
  rw [bound,units_scale l z β,U,add_mul]
  refine add_le_add ?_ ?_
  · calc
      _ = r.mixedCap*(l.val:ℝ)^4 * (β/l.val)^4 * z^3 := by unfold units; ring
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h u)).trans
        (mul_le_mul_of_nonneg_left e (by positivity))
  calc
    _ = (r.lead ρ m*(l.val:ℝ)^4)^2 * (β/l.val)^8 * z^6 := by unfold units; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ h u)

#print axioms stop_bound
#print axioms cap_units
#print axioms cap_all
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
