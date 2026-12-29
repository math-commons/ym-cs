import CircuitCenter
/-!
# The center charge of every cut must be trivial
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

namespace Compressed
variable {b₁ : Fin N → Fin 5}

variable {L : Shape} {T : Field L → Field M}
open Signal

open SiteCut SiteCut.Paired.Axes
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

namespace Based
open YMCS.LatticePaths
variable {U : Field L → Field M} {J : Laws L}

def center (h : Site M → Bool) : Frames M := fun x => if h x then minus else 1

def action (h : Site M → Bool) (e : Links M) (p : Counts N) :=
  if h e.1 = h (Torus.step e.1 e.2) then (1:ℝ) else sign p

lemma link_action (h : Site M → Bool) (e : Links M) (p : Counts N) (V : Field M) :
    atom p (Torus.rotate (center h) V e) = action h e p * atom p (V e) := by
  have b (x : SU) : minus*x*minus=x := by
    rw [mul_assoc,minus_central x,← mul_assoc,minus_two,one_mul]
  unfold Torus.rotate center action
  cases h e.1 <;> cases h (Torus.step e.1 e.2) <;>
    simp only [Bool.false_eq_true,↓reduceIte,one_mul,inv_one,mul_one,minus_inv,
      b,atom_sign, Bool.true_eq_false]
  rw [minus_central,atom_sign]

def parity (p : Index M N) (h : Site M → Bool) := ∏ e, action h e (p e)
def Balanced (p : Index M N) := ∀ h, parity p h = 1

lemma sign_word (h : Site M → Bool) (p : Index M N) (V : Field M) :
    word p (Torus.rotate (center h) V) = parity p h * word p V := by
  simp only [word,link_action,parity,prod_mul_distrib]

lemma center_comm (h : Site M → Bool) (g : Frames M) (W : Field M) :
    Torus.rotate g (Torus.rotate (center h) W) =
      Torus.rotate (center h) (Torus.rotate g W) := by
  have q : g*center h = center h*g := by
    funext x
    simp only [Pi.mul_apply,center]
    split
    · exact minus_central _
    simp
  have z (a b : Frames M) : Torus.rotate a (Torus.rotate b W) = Torus.rotate (a*b) W := by
    funext e
    simp [Torus.rotate,mul_assoc]
  rw [z,z,q]

theorem zero (p : Index M N) (u : ¬Balanced p) (V : Field M) :
    mean p V = 0 := by
  obtain ⟨h,t⟩ := not_forall.mp u
  have a := invariant p V (center h)
  simp only [mean,center_comm,sign_word,Complex.ofReal_mul,integral_const_mul] at a
  have e : (parity p h:ℂ)*mean p V=mean p V := a
  by_contra r
  have z : (parity p h:ℂ) = 1 := mul_right_cancel₀ r (e.trans (one_mul _).symm)
  exact t (by exact_mod_cast z)

#print axioms zero

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
