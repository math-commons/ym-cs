import SlabRankForms

/-!
# Stability of the finite-dimensional test under entrywise limits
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

variable {ι : Type} {J : Filter ι} {δ f g p₀ : ℝ} {u v y : ι → ℝ}
  {D₁ D₂ : ι → Fin m → Fin m → ℂ} {B₁ B₂ : Fin m → Fin m → ℂ}

lemma rank_limit [J.NeBot] (a : Tendsto u J (𝓝 f)) (b : Tendsto v J (𝓝 g))
    (c : Tendsto y J (𝓝 p₀))
    (q₁ : ∀ i j, Tendsto (fun w => D₁ w i j) J (𝓝 (B₁ i j)))
    (q₂ : ∀ i j, Tendsto (fun w => D₂ w i j) J (𝓝 (B₂ i j)))
    (t : ∀ᶠ w in J, RankTest m δ (u w) (v w) (y w) (quad (D₁ w)) (quad (D₂ w))) :
    RankTest m δ f g p₀ (quad B₁) (quad B₂) := by
  unfold RankTest at t ⊢
  obtain ⟨Z,z,e,h,j⟩ := compact_coeff t
  refine ⟨z,e,?_⟩
  have A := a.mono_left (Ultrafilter.of_le J)
  have B := b.mono_left (Ultrafilter.of_le J)
  have C := c.mono_left (Ultrafilter.of_le J)
  have L := quad_limit (A:=D₁) h (fun i k => (q₁ i k).mono_left (Ultrafilter.of_le J))
  have R := quad_limit (A:=D₂) h (fun i k => (q₂ i k).mono_left (Ultrafilter.of_le J))
  have r := (((tendsto_const_nhds (x:=(m:ℝ))).sub
    (((A.mul (C.const_add 1)).pow 2).const_mul (1+δ))).const_mul δ)
  have s := (((A.mul B).const_mul ((m:ℝ)*(1+δ)*2)).mul ((C.const_add 2).mul C))
  exact le_of_tendsto_of_tendsto (r.mul L) (s.mul R) (j.filter_mono (Ultrafilter.of_le J))

def family (l : ℕ) (W : Fin m → StateWord) (L : Period) (u v : ℝ) (i j : Fin m) :=
  sign (W j).data * physical l (pair (move (W i).data u) (move (W j).data v)) L

def labForm (w : Mesh 1) (l : ℕ) (W : Fin m → StateWord)
    (A : ∀ i, Fin (W i).count → Site N) (i j : Fin m) :=
  innerRP (beta 1 w.a) l (entry w l (W i).data (A i)) (entry w l (W j).data (A j))

def locations (N : Shape) (W : Fin m → StateWord)
    (X : ∀ i, Coordinates (W i).count) (w : Mesh 1) (i : Fin m) := lattice N (X i) w

lemma family_limit (l : ℕ) (W : Fin m → StateWord) (u : ℝ)
    (h : ∀ i j, Clear (pair (move (W i).data u) (move (W j).data u)) L)
    (b : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (e : ∀ w, (G w).ref = w.ref)
    (X : ∀ i, Coordinates (W i).count) (t : ∀ i, Tracks (move (W i).data u) (X i)) (i j) :
    Tendsto (fun w => labForm w l W (locations (G w).sides W X w) i j)
      BoxControl.fine (𝓝 (family l W L u u i j)) := by
  refine ((placed_limit l (h i j) b q e (tracks_pair (t i) (t j))).const_mul
    (sign (W j).data)).congr fun w => ?_
  unfold placed Torus.moment labForm innerRP locations
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  rw [entry_star,mul_left_comm (entry ..) (sign (W j).data),Fin.prod_univ_add]
  refine congrArg (sign (W j).data * ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun k _ => by simp [pair,doubled];rfl
  refine prod_congr rfl fun k _ => ?_
  have a := mirror_lattice (G w).sides (X i) (X j) w k
  simp only [pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref ((W j).data.labels k) x U) a

#print axioms rank_limit
#print axioms family_limit

end YMCS.Marked.InfiniteBox
