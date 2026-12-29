import SpanBackward
/-!
# From the Jensen gap to one-sided bounds on all five traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

lemma at_center (h : Close F p C (delta F L c) L) (g : c+c = L+1)
    (q : 0 ≤ delta F L c) :
    C - 602*delta F L c ≤ F (c,c,c)-p*vol (c,c,c) := by
  have d : residual F p C (1,1,1)+3*residual F p C (1,1,L)+
      3*residual F p C (1,L,L)+residual F p C (L,L,L)-
      8*residual F p C (c,c,c) = delta F L c := by
    have u : (c:ℝ)+c=(L:ℝ)+1 := by exact_mod_cast g
    have v := congrArg (fun x : ℝ => p*x^3) u
    simp only [residual,vol,delta,Nat.cast_one]
    linarith only [v]
  have e : -602*delta F L c ≤ residual F p C (c,c,c) := by
    linarith only [d,q,(abs_le.mp h.a).1,(abs_le.mp h.b).1,(abs_le.mp h.d).1,(abs_le.mp h.e).1]
  unfold residual at e
  linarith only [e]

lemma upper (h : residual F p C (x,y,t) ≤ 601*ε)
    (v : exp C ≤ (r:ℝ)+1/8) (nn : 0 ≤ ε) (s : 1203*ε ≤ 1/2) :
    value F p (x,y,t) ≤ exp (C-602*ε) + 2500*((r:ℝ)+1)*ε := by
  have u := (exp_le_exp.mpr (show C-602*ε ≤ C by linarith only [nn])).trans v
  have e := Five.exp_estimate (by positivity) s
  have f := exp_le_exp.mpr
    (show F (x,y,t)-p*vol (x,y,t) ≤ (C-602*ε)+1203*ε by unfold residual at h; linarith only [h])
  rw [exp_add] at f
  unfold value
  linarith only [f,mul_le_mul_of_nonneg_left e (exp_pos (C-602*ε)).le,
    mul_le_mul_of_nonneg_right u nn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) nn,nn]

lemma floor (u : -ε ≤ C) (s : 1203*ε ≤ 1/2) :
    1/2 ≤ exp (C-602*ε) :=
  le_trans (by linarith only [u,s]) (add_one_le_exp (C-602*ε))

#print axioms at_center
#print axioms upper
#print axioms floor

end YMCS.Marked.FiniteLevel.WindowTest
