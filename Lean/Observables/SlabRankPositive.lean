import SlabRankRate

/-!
# Reflection positivity after combining different words at two times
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
variable {D : Plan n} {Y : Coordinates n}

variable {ι : Type} [Fintype ι]

theorem variable_form (l : ℕ) (q : 0 < 2*H)
    (k : ι → ℕ) (W : ∀ i, Plan (k i)) (p : ∀ i, Fits (W i) H) :
    formPositive (fun i j => sign (W j) * physical l (pair (W i) (W j)) (sides H)) := by
  haveI := BoxControl.fine_live
  let A := LengthChange.regular (D:=id) BoxControl.shrinks q
  have v : Tendsto (realGrid q) BoxControl.fine (approach thermalNode (sides H)) := by
    have e : rect_size A A A = sides H := by funext i;fin_cases i <;> rfl
    rw [← e]
    exact rect_limit _ _ _ BoxControl.shrinks
  refine positive_limit (A:=fun w i j => matrixEntry (realGrid q) l w (W i) (W j))
    (F:=BoxControl.fine) ?_ (fun i j => ?_)
  · have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      margin_R (P:=W i) q j ((p i).2.1.2 j) (abs_lt.mp ((p i).2.2 j 2)).2
    exact e.mono fun w h => matrix_positive _ _ _
      (LengthChange.count (A.len w) (A.len w)
        (LengthChange.cut (2*H) w.a) (LengthChange.cut (2*H) w.a)) W h
  exact (placed_limit l ((p i).clear (p j)) v (fun _ => rfl) (fun _ => rfl)
    (tracks_pair (round_tracks _) (round_tracks _))).const_mul _


lemma compress_form (D : (ι × Fin m) → (ι × Fin m) → ℂ)
    (a : formPositive D) (z : Fin m → ℂ) :
    formPositive (fun i j : ι =>
      ∑ p, ∑ q, z p * conj (z q) * D (i,p) (j,q)) := by
  intro c
  refine (a (fun x => c x.1 * z x.2)).trans_eq ?_
  simp only [Fintype.sum_prod_type,map_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

lemma two_scalars (D : Fin 2 → Fin 2 → ℂ) (a : formPositive D) (x y : ℝ) :
    x*y*((D 0 1).re + (D 1 0).re) ≤ x^2 * (D 0 0).re + y^2 * (D 1 1).re := by
  have h := (Complex.nonneg_iff.mp (a ![(x:ℂ),-y])).1
  simp [Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] at h
  linarith only [h]

variable {u v : ℝ} {W : Fin m → StateWord}

lemma family_form (l : ℕ) (a : ∀ i, Fits (move (W i).data u) H)
    (b : ∀ i, Fits (move (W i).data v) H) (z : Fin m → ℂ) (x y : ℝ) (q : 0 < H) :
    let D := fun t s => quad (family l W (sides H) t s) z
    x*y*(D u v+D v u) ≤ x^2*D u u + y^2*D v v := by
  let k := fun i : Fin 2 × Fin m => (W i.2).count
  let V : ∀ i, Plan (k i) := fun i => move (W i.2).data (![u,v] i.1)
  have t : ∀ i, Fits (V i) H := by
    rintro ⟨j,i⟩
    fin_cases j
    · exact a i
    · exact b i
  exact two_scalars _ (compress_form _ (variable_form l (mul_pos two_pos q) k V t) z) x y

lemma family_balance (l : ℕ) (a : ∀ i, Fits (move (W i).data u) H)
    (b : ∀ i, Fits (move (W i).data v) H) (t : ℝ) :
    family l W (sides H) u v = family l W (sides H) (u+t) (v-t) := by
  funext i j
  have y := translation l ((a i).clear (b j)) (clock t)
  rw [balance] at y
  unfold family
  rw [y]

#print axioms variable_form
#print axioms compress_form
#print axioms two_scalars
#print axioms family_form
#print axioms family_balance

end YMCS.Marked.InfiniteBox
