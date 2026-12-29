import PeakForceDescent
import GaugePolar
/-!
# The normalized chord between two real links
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
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}

def segmentQ (g f : SU) (t : ℝ) := g.val + t • (f.val - g.val)

lemma segment_form (g f : SU) (t : ℝ) :
    Slice.Continuation.pairQ (GaugeCover.pair (segmentQ g f t)) = segmentQ g f t := by
  have a (g : SU) : Slice.Continuation.pairQ (GaugeCover.pair g.val) = g.val :=
    Slice.Continuation.pair_recovers g
  simp only [segmentQ,map_add,map_sub,map_smul,a]

lemma segment_change (g f : SU) (s t : ℝ) :
    segmentQ g f t - segmentQ g f s = (t-s) • (f.val-g.val) := by
  rw [segmentQ,segmentQ,add_sub_add_left_eq_sub,sub_smul]

lemma segment_dist (g f : SU) (s t : ℝ) :
    ‖segmentQ g f t - segmentQ g f s‖ = |t-s| * op.d f g := by
  rw [segment_change,norm_smul,Real.norm_eq_abs]
  rfl

def polarLink (X : Block) : SU :=
  if p : ∃ g : SU, X = ‖X‖ • g.val then p.choose else 1

def chordLink (g f : SU) (t : ℝ) := polarLink (segmentQ g f t)

theorem chord_read (g f : SU) (t : ℝ) :
    segmentQ g f t = ‖segmentQ g f t‖ • (chordLink g f t).val := by
  by_cases z : segmentQ g f t = 0
  · rw [z,norm_zero,zero_smul]
  have e := GaugeCover.normalize (segment_form g f t) (norm_pos_iff.mpr z)
  rw [chordLink,polarLink,dif_pos e]
  exact e.choose_spec

lemma chord_unit (g : SU) : polarLink g.val = g := by
  have e : ∃ f : SU, g.val = ‖g.val‖ • f.val := ⟨g,by rw [unit_norm,one_smul]⟩
  have a (f : SU) : ‖g.val‖ • f.val = f.val := by rw [unit_norm,one_smul]
  have z : g.val = e.choose.val := e.choose_spec.trans (a _)
  rw [polarLink,dif_pos e]
  exact Subtype.ext z.symm

theorem chord_zero (g f : SU) : chordLink g f 0 = g := by simp [chordLink,segmentQ,chord_unit]
theorem chord_one (g f : SU) : chordLink g f 1 = f := by simp [chordLink,segmentQ,chord_unit]
theorem chord_self (g : SU) (t : ℝ) : chordLink g g t = g := by simp [chordLink,segmentQ,chord_unit]

#print axioms chord_read
#print axioms chord_zero
#print axioms chord_one
#print axioms chord_self

end YMCS.Peak.Lattice
