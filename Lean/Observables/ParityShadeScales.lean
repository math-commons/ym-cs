import ParityShadeWindow
/-!
# The relative spacings are fixed powers of the block size
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


lemma doubled (hl : 2 < l.val) (a b : ℕ) :
    (l.val:ℝ)^a ≤ 2*(l.val:ℝ)^b ↔ a ≤ b := by
  have k : (2:ℝ) < l.val := by exact_mod_cast hl
  have y : (1:ℝ) ≤ l.val := by linarith
  have p : 0 < (l.val:ℝ)^b := by positivity
  constructor
  · intro h
    by_contra! c
    have t := pow_le_pow_right₀ y (Nat.succ_le_iff.mpr c)
    rw [pow_succ'] at t
    exact (not_lt.mpr (t.trans h)) (mul_lt_mul_of_pos_right k p)
  intro e
  exact (pow_le_pow_right₀ y e).trans (le_mul_of_one_le_left p.le (by norm_num))

lemma below (hl : 2 < l.val) (a b : ℕ) :
    2*(l.val:ℝ)^a ≤ (l.val:ℝ)^b ↔ a < b := by
  have k : (2:ℝ) < l.val := by exact_mod_cast hl
  have y : (1:ℝ) ≤ l.val := by linarith
  have p : 0 < (l.val:ℝ)^a := by positivity
  constructor
  · intro h
    by_contra! c
    have t := pow_le_pow_right₀ y c
    exact (not_lt.mpr (h.trans t)) (lt_mul_of_one_lt_left p (by norm_num))
  intro e
  have t := pow_le_pow_right₀ y (Nat.succ_le_iff.mpr e)
  rw [pow_succ'] at t
  exact (mul_le_mul_of_nonneg_right k.le p.le).trans t

include hL in
lemma end_scale (hg : 0 < g) (v l : ℕ+) (u : ℕ) :
    running (L:=L) (separationIndex v l u) g * stop L g v = 2/(l.val:ℝ)^u := by
  unfold running distance fraction stop
  change 2 * (1 / (16 * ((v.val*l.val^u:ℕ):ℝ))) * L * (g/4) *
    (((16*v.val:ℕ):ℝ) / (L*g/4)) = _
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem lattice_scale (hg : 0 < g)
    (h : CloverRun (separationIndex v l u) j hL P g)
    (endpt : (h.T (Fin.last h.n)).output = stop L g v) (e : tracked S r hL h)
    (i : Fin (h.n+1)) :
    h.x i = 2*(l.val:ℝ)^(h.n-i.val)/(l.val:ℝ)^u := by
  obtain ⟨t⟩ := e
  rw [t.spacing i,endpt,mul_left_comm,end_scale hL hg]
  ring

#print axioms lattice_scale
end YMCS.Torus.ParityClover.Grid
end
