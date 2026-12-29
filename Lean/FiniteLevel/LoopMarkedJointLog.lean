import LoopMarkedGerm

/-!
# A single primitive for the logarithmic changes at all labels
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

variable {X : Type}
structure Masks (sit : I → Set J) (u : X → J → ℂ) (hide : Finset I → X → X) : Prop where
  unit : ∀ x, disk (u x)
  germ : ∀ᶠ v : J → ℝ in 𝓝 0, ∃ x, u x = rc v
  read : ∀ i x, u (hide {i} x) = mask (sit i) (u x)
  empty : ∀ x, hide ∅ x = x
  more : ∀ s i x, hide (insert i s) x = hide s (hide {i} x)

def RootLogs (u : X → J → ℂ) (hide : Finset I → X → X)
    (Z : X → ℂ) (Y : I → Series J) : Prop :=
  ∀ i x, Z x ≠ 0 ∧ ev (u x) (Y i) = Complex.log (Z x / Z (hide {i} x))

def Integrated (u : X → J → ℂ) (hide : Finset I → X → X)
    (Z : X → ℂ) (s : Finset I) (H : Series J) : Prop :=
  ev 0 H = 0 ∧ ∀ x, Z x ≠ 0 ∧ Complex.exp (ev (u x) H) = Z x / Z (hide s x)

variable {sit : I → Set J}
    {u : X → J → ℂ} {hide : Finset I → X → X}
    {Z : X → ℂ} {Y : I → Series J}

variable (d : Masks sit u hide) (g : RootLogs u hide Z Y)
include d g

lemma root_zero (i : I) : ev 0 (Y i) = 0 := by
  obtain ⟨x,hx⟩ := d.germ.self_of_nhds
  rw [rc_zero] at hx
  let y := hide {i} x
  have e : u y = 0 := by unfold y; rw [d.read,hx]; funext j; simp [mask]
  have z : hide {i} y = y := by
    change hide {i} (hide {i} x) = hide {i} x
    rw [← d.more,Finset.insert_eq_of_mem (mem_singleton_self _)]
  rw [← e,(g i y).2,z,div_self (g i y).1,Complex.log_one]

lemma insert_log (s : Finset I) (i : I) {H : Series J}
    (h : Integrated u hide Z s H) :
    Integrated u hide Z (insert i s) (Y i + cut (sit i) H) := by
  have a (x : J → ℂ) (hx : disk x) :
      ev x (Y i + cut (sit i) H) = ev x (Y i) + ev (mask (sit i) x) H := by
    rw [← ev_cut,ev_eq x hx,ev_eq x hx,ev_eq x hx,map_add]
  constructor
  · have e : mask (sit i) 0 = 0 := by funext j; simp [mask]
    rw [a 0 (by intro; simp),root_zero d g,e,h.1,add_zero]
  intro x
  have n := (g i x).1
  have m := (g i (hide {i} x)).1
  refine ⟨n,?_⟩
  rw [a _ (d.unit x),← d.read,Complex.exp_add,(g i x).2,
    Complex.exp_log (div_ne_zero n m),(h.2 _).2,d.more]
  field_simp

theorem integrate_logs [Nonempty I] (s : Finset I) :
    ∃ H, Integrated u hide Z s H := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨0,?_,fun x => ⟨(g i x).1,?_⟩⟩
    · rw [ev_eq 0 (by intro; simp), map_zero]
    rw [ev_eq _ (d.unit x),map_zero,Complex.exp_zero,d.empty,div_self (g i x).1]
  | insert i s _ ih =>
    obtain ⟨H,h⟩ := ih
    exact ⟨_,insert_log d g s i h⟩

theorem recover_log [Fintype J] (s : Finset I) {H : Series J}
    (h : Integrated u hide Z s H) (i : I) (hi : i ∈ s) :
    touch (sit i) H = Y i := by
  apply exp_identifies _ _ _ (root_zero d g i)
  · filter_upwards [d.germ] with v hv
    obtain ⟨x,rfl'⟩ := hv
    have z : hide s (hide {i} x) = hide s x := by
      rw [← d.more,Finset.insert_eq_of_mem hi]
    have n := (h.2 x).1
    have m := (h.2 (hide {i} x)).1
    have r := (h.2 (hide s x)).1
    rw [← rfl',ev_touch _ _ (d.unit x),← d.read,Complex.exp_sub,(h.2 _).2,(h.2 _).2,
      z,(g i x).2,Complex.exp_log (div_ne_zero n m)]
    field_simp
  have e : mask (sit i) 0 = 0 := by funext j; simp [mask]
  rw [ev_touch _ _ (by intro; simp),e,sub_self]

#print axioms root_zero
#print axioms insert_log
#print axioms integrate_logs
#print axioms recover_log
end YMCS.Torus.WilsonLoop.Marked
