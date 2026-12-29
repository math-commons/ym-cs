import BoxLifts

/-!
# Translation invariance in arbitrary physical coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}

def shift (P : Plan m) (b : Period) : Plan m := ⟨P.labels,fun j i => P.pos j i+b i⟩

lemma shift_clear (P : Plan m) (b : Period) (L : Period) :
    Clear (shift P b) L ↔ Clear P L := by
  have d (j k i) : (P.pos j i+b i)/L i - (P.pos k i+b i)/L i =
      P.pos j i/L i - P.pos k i/L i := by ring
  simp only [Clear,location,separated,Set.mem_setOf_eq,shift,d]

lemma moment_shift (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N)
    (y : Site N) : Torus.moment w.a (beta 1 w.a) l w.ref p x =
      Torus.moment w.a (beta 1 w.a) l w.ref p (fun j => x j + y) := by
  unfold Torus.moment
  rw [same_expectation (slide_law y) (fun U => density_slide _ U (beta 1 w.a) l)
    (fun U => ∏ i, Q w.a (beta 1 w.a) l w.ref (p i) (x i) U)
    (continuous_finsetProd _ fun _ _ => ((Y_continuous ..).sub continuous_const).div_const _)]
  simp only [Q,Y_slide]
  rfl

theorem translation (l : ℕ) (h : Clear P L) (b : Period) :
    physical l P L = physical l (shift P b) L := by
  haveI := BoxControl.fine_live
  obtain ⟨G,u,q,e⟩ := shapes h.1
  let Y : Coordinates m := fun w j i => round P w j i + ⌊b i/w.a⌋
  have t : Tracks (shift P b) Y := by
    intro j i
    refine ((round_tracks P j i).add (round_limit (b i))).congr fun w => ?_
    simp only [Y,Int.cast_add,mul_add]
  have v := placed_limit l h u q e (round_tracks P)
  have z := placed_limit l ((shift_clear P b L).mpr h) u q e t
  refine tendsto_nhds_unique (v.congr fun w => ?_) z
  unfold placed
  rw [moment_shift _ _ _ _ (fun i => (⌊b i/w.a⌋ : ℤ) : Site (G w).sides)]
  simp only [Y,shift,Int.cast_add]
  rfl

def offset (P : Plan m) (i : Axis) := 1 + ∑ j, |P.pos j i|

lemma moved (h : Function.Injective P.pos) : Valid (shift P (offset P)) := by
  refine ⟨fun j k e => h (funext fun i => add_right_cancel (congrFun e i)),fun j i => ?_⟩
  have q := single_le_sum (f:=fun j => |P.pos j i|) (fun j _ => abs_nonneg _) (mem_univ j)
  change 0 < P.pos j i + offset P i
  unfold offset
  linarith [neg_le_abs (P.pos j i)]

lemma Inside.clear (h : Inside P L) : Clear P L :=
  stencil_ok h (show Function.Injective (fun j => (base,j) : Fin m → Vertex × Fin m)
    from fun _ _ e => congrArg Prod.snd e)


lemma large_clear (h : Function.Injective P.pos) :
    ∀ᶠ n in atTop, Clear P (periods n n n) :=
  (moved h).rooms.mono fun _ a => (shift_clear ..).mp (inside (moved h) a a a).clear

lemma plane_translate (l : ℕ) (h : Function.Injective P.pos) (b : Period) :
    plane l P = plane l (shift P b) := by
  have j : (fun n => view l P n n n) =ᶠ[atTop] fun n => view l (shift P b) n n n :=
    (large_clear h).mono fun _ e => translation l e b
  unfold plane limUnder
  rw [Filter.map_congr j]

def AllBoxes (l : ℕ) (μ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ᶠ n in atTop, ∀ L : Period, Range n M L →
      Clear P L ∧ dist (physical l P L) (plane l P) ≤ C * exp (-μ)^n

theorem all_boxes (s : Scalar l r) : ∃ μ : ℝ, 0 < μ ∧ AllBoxes l μ := by
  obtain ⟨μ,u,t⟩ := real_boxes s
  refine ⟨μ,u,?_⟩
  intro m P h
  have v := moved h
  obtain ⟨C,a,b⟩ := t _ v
  refine ⟨C,a,fun M => ?_⟩
  filter_upwards [v.rooms,b M] with n g j
  intro L e
  have y := (shift_clear ..).mp (e.inside g v).clear
  refine ⟨y,?_⟩
  rw [translation l y (offset P),plane_translate l h (offset P)]
  exact j L e

#print axioms shift_clear
#print axioms moment_shift
#print axioms translation
#print axioms moved
#print axioms Inside.clear
#print axioms large_clear
#print axioms plane_translate
#print axioms all_boxes

end YMCS.Marked.InfiniteBox
