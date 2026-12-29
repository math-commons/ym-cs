import BoxRealLimit

/-!
# Integer lifts of arbitrary signed physical coordinates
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
abbrev Coordinates (m : ℕ) := Mesh 1 → Fin m → Axis → ℤ
variable {X : Coordinates m}

lemma winding_exists {n : ℕ} [NeZero n] (z : ℤ) :
    ∃ q : ℤ, ((z : ZMod n).val:ℝ) / n + (q:ℝ) = (z:ℝ)/n := by
  have h : ((z - ((z : ZMod n).val:ℤ) : ℤ) : ZMod n) = 0 := by simp
  obtain ⟨b,q⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have k := congrArg (Int.cast : ℤ → ℝ) q
  push_cast at k
  have e : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨b,?_⟩
  field_simp
  linarith

def lift (G : Mesh 1 → Mesh 1) (X : Coordinates m) (w : Mesh 1) : Observation 1 m :=
  ⟨G w, fun j i => (X w j i : ℤ),fun j i =>
    (winding_exists (n:=((G w).sides i).val) (X w j i)).choose⟩

def Tracks (P : Plan m) (X : Coordinates m) := ∀ j i,
  Tendsto (fun w => w.a * (X w j i:ℝ)) BoxControl.fine (𝓝 (P.pos j i))

def location (P : Plan m) (L : Period) : Samples m :=
  (L,fun j i => P.pos j i/L i)

def Clear (P : Plan m) (L : Period) := location P L ∈ separated m

lemma lift_limit (h : Clear P L) (v : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (t : Tracks P X) :
    Tendsto (lift G X) BoxControl.fine (approach fieldNode (location P L)) := by
  have y := tendsto_comap_iff.mp v
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (y.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_)))
  have b := tendsto_pi_nhds.mp y.snd_nhds i
  change Tendsto (fun w => (G w).a * (((G w).sides i).val:ℝ)) _ (𝓝 (L i)) at b
  simp only [q] at b
  refine ((t j i).div b (h.1 i).ne').congr fun w => ?_
  exact (mul_div_mul_left _ _ w.pos.ne').trans
    (winding_exists (n:=((G w).sides i).val) (X w j i)).choose_spec.symm

lemma round_limit (x : ℝ) :
    Tendsto (fun w => w.a * (⌊x/w.a⌋:ℝ)) BoxControl.fine (𝓝 x) := by
  have u := (tendsto_const_nhds (x:=x)).sub BoxControl.shrinks
  rw [sub_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds
    (fun w => ?_) (fun w => ?_)
  · have y := (div_lt_iff₀ w.pos).mp (Int.lt_floor_add_one (x/w.a))
    dsimp
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ w.pos).mp (Int.floor_le _)

def round (P : Plan m) : Coordinates m := fun w j i => ⌊P.pos j i/w.a⌋

lemma round_tracks (P : Plan m) : Tracks P (round P) := fun j i => round_limit (P.pos j i)


def placed (G : Mesh 1 → Mesh 1) (l : ℕ) (P : Plan m) (X : Coordinates m) (w : Mesh 1) :=
  Torus.moment w.a (beta 1 w.a) l w.ref P.labels (fun j i => (X w j i : ℤ) :
    Fin m → Site (G w).sides)

theorem placed_limit (l : ℕ) (h : Clear P L)
    (v : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (e : ∀ w, (G w).ref = w.ref) (t : Tracks P X) :
    Tendsto (placed G l P X) BoxControl.fine (𝓝 (physical l P L)) := by
  have u := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos P.labels).2 _
    h).2.comp (lift_limit h v q t)
  refine u.congr fun w => ?_
  simp only [Function.comp_apply,Torus.reading,lift,placed,q,e]


theorem shapes (h : L ∈ sizes) :
    ∃ G : Mesh 1 → Mesh 1, Tendsto G BoxControl.fine (approach thermalNode L) ∧
      (∀ w, (G w).a = w.a) ∧ ∀ w, (G w).ref = w.ref := by
  let R := fun i => LengthChange.regular (D:=id) BoxControl.shrinks (h i)
  have y : rect_size (R 2) (R 0) (R 1) = L := by funext i; fin_cases i <;> rfl
  have u := rect_limit (R 2) (R 0) (R 1) BoxControl.shrinks
  rw [y] at u
  exact ⟨_,u,fun _ => rfl,fun _ => rfl⟩

#print axioms winding_exists
#print axioms lift_limit
#print axioms round_limit
#print axioms round_tracks
#print axioms placed_limit
#print axioms shapes

end YMCS.Marked.InfiniteBox
