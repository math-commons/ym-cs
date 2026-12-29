import FusionHigh

/-!
# Reflected cuts at arbitrary fixed physical lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

structure Span where
  edge : Mesh 1 → ℕ
  size : ℝ
  pos : 0 < size
  reaches : Stress.tracks Mesh.a BoxControl.fine (slots edge) size

def realSpan (p : 0 < u) : Span := ⟨extra u,u,p,extra_limit p⟩

def regular (o : 0 < n) : Span :=
  ⟨fun w => cut w n,length n,BoxControl.positive o,BoxControl.count_limit o⟩

def Span.beam (c : Span) : Beam :=
  ⟨slots c.edge,fun _ => by unfold slots LengthChange.side; omega,c.size,c.pos,c.reaches⟩

variable {a b c d : Span}

def Fits (P : Plan m) (c : Span) := ∀ j i, 0 < P.pos j i ∧ P.pos j i < c.size/2

lemma Fits.spin_room (h : Fits P c) : Fits (spin P) c := fun j i => h j (cyc i)

lemma Fits.mono (h : Fits P c) (v : c.size ≤ d.size) : Fits P d :=
  fun j i => ⟨(h j i).1,(h j i).2.trans_le (by linarith)⟩

lemma Fits.scheduled (h : Fits P c) (o : 0 < n) (v : c.size ≤ length n) : Room P n := by
  unfold BoxControl.length at v
  exact ⟨o,fun j i => ⟨(h j i).1,(h j i).2.trans_le (by linarith)⟩⟩

lemma Fits.inside (h : Fits P c) (y : Valid P) :
    Inside P (rect_size c.beam c.beam c.beam) := by
  have e : rect_size c.beam c.beam c.beam = fun _ => c.size := by funext i;fin_cases i <;> rfl
  rw [e]
  exact ⟨fun _ => c.pos,y.1,h⟩

lemma eventual_schedule (c : Span) : ∀ᶠ n in atTop, c.size < length n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)/3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_gt_atTop c.size)] with n h
  unfold BoxControl.length; linarith [c.pos]

def Ready (P : Plan m) (c : Span) (w : Mesh 1) :=
  ∀ j i, 2 ≤ Shell.blocks (P.pos j i) w ∧ Shell.blocks (P.pos j i) w + 2 < c.edge w

lemma Fits.safe (h : Fits P c) : ∀ᶠ w in BoxControl.fine, Ready P c w := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
  obtain ⟨p,q⟩ := h j i
  have v := Shell.block_length (r:=id) BoxControl.shrinks p
  have d := (v.add (BoxControl.shrinks.mul_const 3)).const_mul 2
  rw [zero_mul,add_zero] at d
  have t := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt v p,d.eventually_lt c.reaches (by linarith)] with w a b
  let z := Shell.blocks (P.pos j i) w
  change w.a * 1 < w.a * (z:ℝ) at a
  change 2 * (w.a * (z:ℝ) + w.a * 3) < w.a * (slots c.edge w:ℝ) at b
  have x : 1 < z := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add,mul_left_comm] at b
  have y : 2*(z + 3) < slots c.edge w := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  unfold slots LengthChange.side at y
  change 2 ≤ z ∧ z+2 < _
  omega

#print axioms Fits.spin_room
#print axioms Fits.mono
#print axioms Fits.scheduled
#print axioms Fits.inside
#print axioms eventual_schedule
#print axioms Fits.safe

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
