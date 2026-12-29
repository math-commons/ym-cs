import TimeRatio

/-!
# Passage to all orders in the connected ratios
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

lemma first_limit (a : Fine A l) (d : Smooth f)
    (h : All A l (fun i n => exp (B i n)) (fun t => exp (f t))) :
    All A l (ratio A B 1) (negD f) := by
  intro r
  have y := ((h r).ahead a).inv a (fun _ _ => (exp_pos _).ne') (fun _ _ => (exp_pos _).ne')
  apply (((h (r+1)).2.2).mul y a).replace (first a B)
  intro t u
  simp only [negD,((d.diff t u).hasDerivAt.exp).deriv]
  field_simp

lemma raised_limit (a : Fine A l) (v : 0 < n)
    (h : All A l (ratio A B n) g) : All A l (raised A B n) (fun _ => 1) := by
  intro r
  have y := a.2.pow n
  rw [zero_pow v.ne'] at y
  have c := constant (l:=l) (tendsto_const_nhds (x:=(1:ℝ))) A r
  exact (c.add ((constant y A r).mul (h r) a)).replace (together a B n) (by simp)

lemma next_limit (a : Fine A l) (v : 0 < n)
    (h : All A l (ratio A B n) g) : All A l (ratio A B (n+1)) (negD g) := by
  intro r
  have z := ((raised_limit a v h r).ahead a).inv a
    (fun _ _ => (exp_pos _).ne') (fun _ _ => one_ne_zero)
  exact ((h (r+1)).2.2.mul z a).replace (successor a B n) (by simp)

theorem ratios (a : Fine A l) (d : Smooth f)
    (h : All A l (fun i n => exp (B i n)) (fun t => exp (f t))) (v : 0 < n) :
    All A l (ratio A B n) (signs f n) := by
  induction n,v using Nat.le_induction with
  | base => exact first_limit a d h
  | succ n v ih => exact next_limit a v ih

#print axioms first_limit
#print axioms raised_limit
#print axioms next_limit
#print axioms ratios

end YMCS.Marked.Stress.Time
