import SlabPadSeed

/-!
# The four-point rectangle is a face of the limiting eight-corner array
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
open Five.Exterior
open ThermalBound (Scalar)
variable {V : Fin n → Vertex}

def face (e : Axis) (j : Fin 4) (i : Axis) : Bool := decide (codes e j i = 0)

lemma face_code (e : Axis) (j : Fin 4) (i : Axis) :
    code 2 (face e j) i = codes e j i := by
  by_cases p : i = 2
  · fin_cases j <;> simp [code,face,codes,p,alongFlag]
  by_cases q : i = e
  · subst e
    fin_cases j <;> simp [code,face,codes,p,acrossFlag]
  simp [code,face,codes,p,q]

lemma face_inj (p : e ≠ 2) : Function.Injective (face e) := by
  intro j k h
  by_contra v
  obtain ⟨i,t⟩ := BoxControl.inject p j k v
  rw [← face_code,← face_code e k,h] at t
  contradiction

lemma face_pattern (a b c : ℕ) (e : Axis) :
    pattern a b c 2 (face e) = shapeAt a b c e := by
  simp only [pattern,shapeAt,face_code]

theorem pattern_le {W : Samples n → ℂ}
    (h : Returns fieldNode (localRead l (fun _ : Fin n => diag i)) (separated n) W)
    (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (e : Axis) (p : Function.Injective V)
    (q : Bounded l a b c H) : ‖W (pattern a b c e V)‖ ≤ H^n := by
  haveI := fine_live
  have t := (h.2 _ (good_pattern A B D e p)).2.comp (arrive A B D e V)
  apply le_of_tendsto t.norm
  filter_upwards [q] with w y
  have u := y i e (univ.image V)
  rw [card_image_of_injective _ p,card_univ,Fintype.card_fin] at u
  exact (congrArg norm (read_sample l (by omega : 0 < a) (by omega : 0 < b)
    (by omega : 0 < c) i e p w)).symm.le.trans u

lemma face_le {W : Samples 4 → ℂ} (h : FourLimit l i W)
    (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (p : e ≠ 2) (q : Bounded l a b c H) :
    |(W (shapeAt a b c e)).re| ≤ H^4 := by
  rw [← face_pattern]
  exact (Complex.abs_re_le_norm _).trans (pattern_le h A B D _ (face_inj p) q)

#print axioms face_code
#print axioms face_inj
#print axioms face_pattern
#print axioms pattern_le
#print axioms face_le

end YMCS.Marked.Padding
