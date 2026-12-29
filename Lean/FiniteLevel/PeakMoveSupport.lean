import PeakMoveProbe
/-!
# Exact support of the perturbation and all of its face terms
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}

def LocalProbe (V : Axis → Sections M) (o : Site M) (h R : ℝ) :=
  ∀ i x, R < radius h o x → V i x = 0

theorem probe_local (o : Site M) (h : ℝ) (hr : 0 < R) (N : ℕ) (F : Axis → Uniform M) :
    LocalProbe (probe o h R N F) o h (2*geo R N) := by
  intro i x hx
  have e : shade (radius h o) R N x = 0 :=
    Classical.byContradiction (fun a => hx.not_ge (shade_in _ hr N x a))
  rw [probe,band,cut_at,e,zero_smul]

lemma bracket_zero : lieBracket 0 0 = 0 := by
  have e : Colour.lie 0 = 0 := norm_eq_zero.mp (by rw [lie_isometry,norm_zero])
  apply Colour.faithful
  rw [bracket_lie,e,sub_self]

lemma LocalProbe.transported (p : LocalProbe V o h R) (U : Field M)
    (hh : 0 < h) (e : R+h < radius h o x) (i j : Axis) :
    transport U i (V j) x = 0 := by
  have a := (abs_le.mp ((radius_radial hh o).step x i)).1
  rw [transport_at,p j _ (by linarith),map_zero]

theorem LocalProbe.off (p : LocalProbe V o h R) (U : Field M)
    (hh : 0 < h) (e : R+h < radius h o x) (a : ℝ) (i : Axis) :
    linearFace U h V i x = 0 ∧ squareFace V i x = 0 ∧ remnant U h a V i x = 0 := by
  have z (j : Axis) := p j x (by linarith)
  have f : linearFace U h V i x = 0 := by
    simp only [linearFace,Shift.curl,D,PiLp.sub_apply,PiLp.smul_apply,p.transported U hh e,
      z,sub_zero,smul_zero]
  have b : squareFace V i x = 0 := by rw [squareFace,z,z,bracket_zero]
  have eq (j k : Axis) : Torus.face (twist U (a*h) V) x j k = Torus.face U x j k := by
    have q₀ (j k : Axis) : V k (Torus.step x j) = 0 :=
      p k _ (by linarith only [e,(abs_le.mp ((radius_radial hh o).step x j)).1])
    unfold Torus.face
    rw [twist_off U _ V _ (z j),twist_off U _ V _ (q₀ j k),twist_off U _ V _ (q₀ k j),
      twist_off U _ V _ (z k)]
  refine ⟨f,b,?_⟩
  simp only [remnant,predicted,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,dual,eq,
    f,b,smul_zero,add_zero,sub_self]

#print axioms probe_local
#print axioms LocalProbe.off

end YMCS.Peak.Lattice
