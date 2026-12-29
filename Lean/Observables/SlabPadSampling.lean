import SlabPadNodes

/-!
# Every injective subset of the array has a separated limit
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

lemma distinct (e : Axis) (h : Function.Injective V) {j k : Fin n} (p : j ≠ k) :
    ∃ i, code e (V j) i ≠ code e (V k) i := by
  by_contra! x
  refine p (h (funext fun i => ?_))
  specialize x i
  unfold code at x
  by_cases g : i = e <;> cases a : V j i <;> cases b : V k i <;> simp_all

lemma good_pattern (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (e : Axis)
    (h : Function.Injective V) : pattern a b c e V ∈ separated n := by
  constructor
  · exact (separated_four A B D (by decide : (0:Axis) ≠ 2)).1
  intro j k v
  obtain ⟨i,t⟩ := distinct e h v
  refine ⟨i,?_⟩
  have w := axes A B D i
  have x := code_le e (V j) i
  have y := code_le e (V k) i
  have r := ThermalBound.no_integer (k:=2*whole a b c i) (by omega : code e (V j) i < _)
    (by omega : code e (V k) i < _) t
  push_cast at r
  exact r

lemma arrive (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (e : Axis) (V : Fin n → Vertex) :
    Tendsto (array (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e V)
      BoxControl.fine (approach fieldNode (pattern a b c e V)) := by
  have z := tendsto_comap_iff.mp (rect_limit (arm (by omega : 0 < c)) (arm (by omega : 0 < a))
    (arm (by omega : 0 < b)) BoxControl.shrinks)
  refine tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_)))
  have r := axes A B D i
  refine (position_limit (code e (V j) i) (if V j i then 0 else 1)
    (by omega : 0 < whole a b c i)).congr fun w => ?_
  let o := array (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e V w
  change _ = ((o.node j i).val:ℝ) / (o.grid.sides i).val + ((0:ℤ):ℝ)
  have q : (o.grid.sides i).val = 2*(unit w*whole a b c i) :=
    side_value (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e i w
  unfold o at *
  rw [at_point A B D,q,Int.cast_zero,add_zero]


def sample (l a b c : ℕ) (i e : Axis) (T : Finset Vertex) (w : Mesh 1) :=
  value w.a (beta 1 w.a) l i
    (anchor (dim (full w c) (full w a) (full w b)) w e) 0 T

lemma read_sample (l : ℕ) (A : 0 < a) (B : 0 < b) (D : 0 < c) (i e : Axis)
    (h : Function.Injective V) (w : Mesh 1) :
    sample l a b c i e (univ.image V) w =
      localRead l (fun _ => diag i) (array A B D e V w) := by
  let x := anchor (dim (full w c) (full w a) (full w b)) w e
  have y := same_expectation (slide_law (fun j => x j + 1 : Site _))
    (fun U => density_slide _ U (beta 1 w.a) l) _ (word_cont w.a (beta 1 w.a) l i x 0 (univ.image V))
  unfold sample value
  refine y.trans ?_
  apply congrArg (expectation (beta 1 w.a) (l:ℤ))
  funext U
  simp only [word,prod_image h.injOn,ThermalBound.local_slide,add_zero]
  rfl

#print axioms distinct
#print axioms good_pattern
#print axioms arrive
#print axioms read_sample

end YMCS.Marked.Padding
