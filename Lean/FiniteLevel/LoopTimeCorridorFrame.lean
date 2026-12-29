import LoopTimeCorridorTape
/-!
# Removing arbitrarily many earlier Wilson factors by successive endpoint estimates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m q : ℤ}

structure Frame (l : ℕ) (f : Obs i) (q m : ℤ) (M : ℝ) : Prop where
  hot : Hot i
  width : 0 < q
  split : q+q ≤ length i
  margin : m ≤ q
  forward : ∀ t, 0 ≤ t → t ≤ q → Safe (tr t f)
  backward : Safe (tr (-q) (twin (tr q f)))
  one : 1 ≤ M
  start : sq l f ≤ M
  first : Small l f m M
  second : Small l (tr (q+q-length i) f) m M

variable {M : ℝ} {w : Tape ℤ} (h : Frame l f q m M)
include h

lemma Frame.cont : Continuous f := by
  have a := (h.forward 0 le_rfl h.width.le).1
  rwa [tr_zero] at a

variable (D : ℕ → Spatial (Bath.volume i))

lemma Frame.far (v : Fits w d) (s : d ≤ q) :
    sq l (tr q (read D w * f)) ≤ M := by
  rw [tr_mul]
  have u : WireRead (i:=i) (read D w) := ⟨D,w,rfl⟩
  refine split_bound h.hot (tr_cont _ h.cont) (u.shift _) h.backward
    (wire_opposite _ h.split v s h.width) h.one (m:=m) ?_ ?_ h.margin
      (by have := h.margin; have := h.split; omega)
  · rw [tr_tr,neg_add_cancel,tr_zero]
    exact h.first
  rw [tr_tr,show q - length i + q = q+q-length i by omega]
  exact h.second

lemma Frame.move_safe (v : Fits w d) (r : 0 ≤ d) (s : d ≤ q) :
    Safe (tr d (read D w * f)) := by
  rw [tr_mul]
  exact safe_mul (wire_position _ h.split v le_rfl s) (h.forward _ r s)

lemma Frame.from_start (v : Fits w d) (r : 0 ≤ d) (p : d ≤ k) (s : k ≤ q)
    (e : sq l (tr d (read D w * f)) ≤ M) :
    sq l (tr k (read D w * f)) ≤ M := by
  refine interpolated _ h.hot ((read_cont _ _).mul h.cont) ?_ e (h.far D v (p.trans s)) p s
  intro t x y
  rw [tr_mul]
  exact safe_mul (wire_position _ h.split v x y) (h.forward _ (r.trans x) y)

lemma Frame.one_less (v : Fits w d) (r : 0 ≤ d) (s : d ≤ q) (j : ℕ) :
    sq l (attach i (D j) (tr d (read D w * f))) ≤ sq l (tr d (read D w * f)) := by
  have a := site_contract (l:=l) h.hot (fun _ : Unit => tr d (read D w * f))
    (fun _ => h.move_safe D v r s) (D j)
  exact sub_nonneg.mp (Complex.nonneg_iff.mp (LinkRP.diag_pos a ())).1

theorem Frame.bound (v : Fits w d) (r : 0 ≤ d) (s : d ≤ q) :
    sq l (tr d (read D w * f)) ≤ M := by
  generalize e : w.length = n
  induction n generalizing w d with
  | zero =>
    rw [List.length_eq_zero_iff.mp e]
    refine h.from_start D (d:=0) (fun _ b => by cases b) le_rfl r s ?_
    rw [tr_zero,show read D [] = 1 from rfl,one_mul]
    exact h.start
  | succ n ih =>
    obtain ⟨x,y,j⟩ := Corridor.first w (by intro u; simp [u] at e)
    obtain ⟨u,t,b⟩ := List.append_of_mem y
    have p := v x y
    have g : Fits w (-x.1) := by
      intro a k
      have z := j a k
      exact ⟨by omega,(v a k).2⟩
    have z : Fits (u++t) (-x.1) := by
      intro a k
      apply g
      rw [b]
      rcases List.mem_append.mp k with m|m
      · exact List.mem_append_left _ m
      exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
    have a : 0 ≤ -x.1 := by omega
    have k : -x.1 ≤ d := by omega
    have u₁ : (u++t).length = n := by
      simp only [b,List.length_append,List.length_cons] at e ⊢
      omega
    refine h.from_start D g a k s ?_
    rw [b,attach_at]
    exact (h.one_less D z a (k.trans s) _).trans (ih z a (k.trans s) u₁)

end Corridor
end Mixed

#print axioms Mixed.Corridor.Frame.cont
#print axioms Mixed.Corridor.Frame.far
#print axioms Mixed.Corridor.Frame.move_safe
#print axioms Mixed.Corridor.Frame.from_start
#print axioms Mixed.Corridor.Frame.one_less
#print axioms Mixed.Corridor.Frame.bound

end YMCS.Torus.WilsonLoop.Time
