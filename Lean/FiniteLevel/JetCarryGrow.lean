import JetCarryExtend
/-!
# The successor fields and the exact mixed transfer identity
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
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
lemma Rule.cap_leaf {r : Rule p} {z : ℝ} (hz : 0 < z) (h : r.threshold ≤ β) :
    2*r.leaf z β ≤ r.cap * units z β := by
  have t := units_pos hz (r.floor.trans_le (r.threshold_floor.trans h))
  have m := (r.mult_bounds h).2
  have := r.size
  unfold Rule.leaf Rule.cap
  calc
    _ ≤ 2*(r.D * units z β * 2) := by gcongr
    _ ≤ _ := by nlinarith

lemma Rule.cap_bond {r : Rule p} {z : ℝ} (hz : 0 < z) (h : r.threshold ≤ β) :
    2*r.bond z β ≤ r.mixedCap * units z β := by
  have v := r.floor.trans_le (r.threshold_floor.trans h)
  have t := units_pos hz v
  have m := (r.mult_bounds h).2
  have := r.H_pos
  have := r.decay
  have j : exp (-(r.c*(z*β))) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold Rule.bond Rule.mixedCap
  calc
    _ ≤ 2*(r.H * units z β * 2 * 1) := by gcongr
    _ = _ := by ring

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)

structure Follows : Prop where
  raw : ∀ i U, Reenters p.t p.c U → e.φ i U = w.means d i U
  centered : ∀ U, Reenters p.t p.c U → e.ψ U = w.connected d U - w.connected d 1

theorem grow : ∃ e : State r X z w.D.output w.F, w.Follows d e := by
  have h := r.threshold_floor.trans w.floor
  have u (i : Fin 2) := (w.step d).conditional_regular (d.regular i).1 (d.regular i).2
  choose φ reg cap run exactMean using fun i =>
    extend_raw (w.means_run d i) h (r.leaf_pos w.hz w.floor) (u i).1 (u i).2
  obtain ⟨m,g⟩ := (w.old d).combined_regular
  obtain ⟨ψ,v,t,k,y,b⟩ := extend_centered (w.connected_run d) h (r.bond_pos w.hz w.floor) m g
  exact ⟨⟨φ,ψ,reg,v,y,run,k,fun i => (cap i).relax (Rule.cap_leaf w.hz w.floor),
    t.relax (Rule.cap_bond w.hz w.floor)⟩,exactMean,b⟩

def increment := (w.old d).change + (w.step d).value

def target (V : Field w.M) := e.observable V + w.increment d

theorem transfer (u : w.Follows d e) :
    FiberGap w.U.cut (heat τ w.ε) p.r₀ 0 w.J (w.old d).centered (w.target d e) := by
  intro U h
  have q := w.inside U h
  have t := (w.old d).combined_read q
  have a : (w.step d).conditional (w.old d).centered U = w.target d e U := by
    rw [t,target,State.observable,u.centered _ q,u.raw 0 _ q,u.raw 1 _ q]
    rfl
  have b := (div_eq_iff (cut_live w.cut q)).mp a
  rw [zero_mul]
  exact (norm_eq_zero.mpr (sub_eq_zero.mpr b)).le

#print axioms grow
#print axioms transfer
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
