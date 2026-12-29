import QuantizedChange

/-!
# The joint Gram table of every finite stationary list with the vacuum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

open Multiples (Packet Represents merge merge_rel reorder representation)
variable [CompleteSpace E]
variable {R₀ : E →L[ℂ] E →L[ℂ] E}

open Quantize (pull keep two)
variable {t₀ : Fin n} {U : Fin n → Fin m → ℂ}
variable {V : Fin m → E} {Y₀ : Fin n → E}

lemma basis_rows (p : Scalar l r) (g : Theory l A φ) :
    ∃ (n : ℕ) (W : Fin n → StateWord), ∀ x : E, invariant A x →
      ∃ u, FourStrip.linear u (rows A φ W) = x := by
  obtain ⟨d,_,_⟩ := FourStrip.dimension p g
  haveI := d
  let m := Module.finrank ℂ (fixedSpace A)
  obtain ⟨W,w⟩ := Inertia.selection g (show m ≤ Module.finrank ℂ (fixedSpace A) from le_rfl)
  let V (i) := vacuumPart A (φ (W i))
  have s : Submodule.span ℂ (Set.range V) ≤ fixedSpace A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (fixed_iff _).mpr (vac_fixed _ _)
  have j := Submodule.eq_of_le_of_finrank_eq s ((finrank_span_eq_card w).trans (Fintype.card_fin m))
  refine ⟨m,W,fun x h => ?_⟩
  have a : x ∈ Submodule.span ℂ (Set.range V) := j.symm ▸ (fixed_iff _).mpr h
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp a

lemma with_unit (p : Scalar l r) (g : Theory l A φ)
    (h : ∀ i, invariant A (Y₀ i)) (u : Y₀ t₀ = φ empty) :
    ∃ (m : ℕ) (W : Fin (m+1) → StateWord) (U : Fin n → Fin (m+1) → ℂ),
      W 0 = empty ∧ keep U t₀ 0 ∧ ∀ i, FourStrip.linear (U i) (rows A φ W) = Y₀ i := by
  obtain ⟨m,W,r⟩ := basis_rows p g
  choose v b using fun i => r (Y₀ i) (h i)
  let D : Fin (m+1) → StateWord := Fin.cons empty W
  let U (i : Fin n) : Fin (m+1) → ℂ :=
    if i = t₀ then (fun j => if j = 0 then 1 else 0) else Fin.cons 0 (v i)
  refine ⟨m,D,U,rfl,fun j => by simp [U],?_⟩
  intro i
  by_cases a : i = t₀
  · subst i
    simp [U,FourStrip.linear,ite_smul,rows,D,u,(vac_proj _ _).mpr g.vacuum.2]
  simp only [U,if_neg a,FourStrip.linear,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    zero_smul,zero_add,rows,D]
  exact b i

theorem lists (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ) (e : Represents A φ R₀)
    (h : ∀ i, invariant A (Y₀ i)) (u : Y₀ t₀ = φ empty) :
    realizes R₀ d t₀ Y₀ := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  obtain ⟨m,W,U,x,y,z⟩ := with_unit s p h u
  exact realizes.apply (V:=rows A φ W) (full f a b v p e x) y z

#print axioms basis_rows
#print axioms with_unit
#print axioms lists

end YMCS.Marked.InfiniteBox.Quantized
