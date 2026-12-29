import QuantizedLists

/-!
# Every sector has an integer multiplicity at the thermal rank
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

lemma realizes.integer (g : Theory l A φ) (e : Represents A φ R₀) (f : realizes R₀ d o V)
    (h : V o = φ empty) (i : Fin m) (a : invariant A (V i))
    (b : R₀ (V i) (V i) = V i) (k : ⟪φ empty,V i⟫_ℂ = ⟪V i,V i⟫_ℂ) :
    ∃ n : ℕ, (n:ℝ) = d * ‖V i‖^2 := by
  have w : R₀ (V i) (φ empty) = V i := (e.apply_unit g _).trans ((vac_proj _ _).mpr a)
  have u : (Quantize.rate d (pairings V) i i).re = d * ‖V i‖^2 := by
    rw [Quantize.rate,pairings,Complex.re_ofReal_mul,Crossing.self_real]
  rw [← u]
  unfold realizes at f
  apply Quantize.Fits.integer f i
  all_goals simp only [Quantize.rate,mulTable,pairings,h,b,w,e.identity g,k]

open Multiples (Sectors)

theorem multiplicity (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = d * S.weight i := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  let V : Fin 2 → E := ![φ empty,S.vec i]
  have h : ∀ j, invariant A (V j) := by
    intro j
    fin_cases j
    · exact p.vacuum.2
    exact (S.joint i).1
  have w := lists f a b v p e h (show V 0 = φ empty from rfl)
  have k : ⟪φ empty,S.vec i⟫_ℂ = ⟪S.vec i,S.vec i⟫_ℂ := by
    simpa only [S.proj_empty e p] using (S.compress s p e i (φ empty) (φ empty)).symm
  obtain ⟨n,y⟩ := w.integer p e rfl 1 (h 1) (S.own s p e i) k
  change (n:ℝ) = d * S.weight i at y
  exact ⟨n,Nat.cast_pos (α:=ℝ) |>.mp (y.symm ▸ mul_pos (Nat.cast_pos.mpr b) (S.weight_pos i)),y⟩

#print axioms realizes.integer
#print axioms multiplicity

end YMCS.Marked.InfiniteBox.Quantized
