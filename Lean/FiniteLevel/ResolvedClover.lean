import ResolvedStable
/-!
# Matched clover and Wilson observations at arbitrarily fine fixed stops
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace YMCS.Level

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox YMCS.Marked.InfiniteBox
variable {l : ℕ+} {k : ℕ} {V : ℝ}


def Shared (t : Trial l k) (V : ℝ) :=
  let z := t.free.size / 4
  ∃ A R : ℝ, ∃ᶠ F : ℝ in atTop, ∃ q : ℕ, ((nested l q).val:ℝ) = z * F ∧
    ReadyAt t.scheme (cube (nested l q)) F (t.d*z) A R ∧
    Canonical.Inside V (cube (nested l q)) F

theorem Trial.shared (t : Trial l k) (m : 1 < l.val) (w : t.free.size ≤ min 1 V) :
    Shared t V := by
  let z := t.free.size / 4
  have pos := t.free.pos
  have h : 0 < z := by unfold z; positivity
  obtain ⟨a,b⟩ := le_min_iff.mp w
  have y : z^3 ≤ V := by
    have e : z ≤ 1 := by unfold z; linarith
    calc
      z^3 ≤ z^1 := pow_le_pow_of_le_one h.le e (by decide)
      _ ≤ V := by rw [pow_one]; unfold z; linarith
  have p := PureLadders.stops (S:=t.scheme) t.ladders h t.small
  have c := (volume_rate h t.small).2.2.trans t.decay
  obtain ⟨A,R,u⟩ := p.cube h c m
  refine ⟨A,R,?_⟩
  apply (u.and_eventually (eventually_gt_atTop 0)).mono
  rintro F ⟨⟨q,eq,d⟩,v⟩
  have f := exact_size (M := cube (nested l q)) (F := F) (z := z) (fun _ => eq)
  exact ⟨q,eq,d,v,f.2.trans (mul_le_mul_of_nonneg_right y (by positivity))⟩

#print axioms Trial.shared

end YMCS.Level
