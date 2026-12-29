import SlabPadGrowth

/-!
# Cancellation of the extensive counterterm in the cost of extending a slab
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}

lemma log_equation (w : Mesh 1) (l a b : ℕ) (e : t = r+1+s) :
    Stress.panel w l (LengthChange.side r r) a b +
      Stress.panel w l (LengthChange.side s s) a b -
      Stress.panel w l (LengthChange.side t t) a b =
    log (mass (beta 1 w.a) l a b r r) + log (mass (beta 1 w.a) l a b s s) -
      log (mass (beta 1 w.a) l a b t t) := by
  subst t
  simp only [Stress.panel,ShortTrace.normalized,LengthChange.side,mass,rect]
  rw [LengthChange.volume a b (r+1+r+1) (by omega),
      LengthChange.volume a b (s+1+s+1) (by omega),
      LengthChange.volume a b (r+1+s+1+(r+1+s)+1) (by omega)]
  push_cast
  ring

lemma toll_eq (w : Mesh 1) (l a b : ℕ) (p : 0 < c) (q : c < d) :
    toll l a b c d w =
      exp (Stress.panel w l (full w c) (full w a) (full w b) +
        Stress.panel w l (full w (d-c)) (full w a) (full w b) -
        Stress.panel w l (full w d) (full w a) (full w b)) := by
  have z : 0 ≤ beta 1 w.a := by have := w.pos;unfold beta;positivity
  unfold BoxControl.full
  rw [log_equation _ _ _ _ (cut_sum w p q),exp_sub,exp_add,
    exp_log (mass_pos z _ _ _ _),exp_log (mass_pos z _ _ _ _),exp_log (mass_pos z _ _ _ _)]
  rfl

def bill (P : Period → ℝ) (a b c d : ℕ) :=
  exp (Stress.rect P (length c) (length a) (length b) +
    Stress.rect P (length (d-c)) (length a) (length b) -
    Stress.rect P (length d) (length a) (length b))

theorem toll_limit (f : Replicas.Profile l P) (x : 0 < a) (y : 0 < b) (p : 0 < c) (q : c < d) :
    Tendsto (toll l a b c d) BoxControl.fine (𝓝 (bill P a b c d)) := by
  have h := Stress.panel_limit (Q:=id) (M:=fun w => full w a) (J:=fun w => full w b)
    f BoxControl.shrinks (positive x) (positive y) (count_limit x) (count_limit y)
  have v (j : ℕ) (u : 0 < j) := h _ (positive u) _ (count_limit u)
  exact (((v c p).add (v (d-c) (by omega))).sub (v d (by omega))).rexp.congr fun w =>
    (toll_eq w l a b p q).symm

#print axioms log_equation
#print axioms toll_eq
#print axioms toll_limit

end YMCS.Marked.Padding
