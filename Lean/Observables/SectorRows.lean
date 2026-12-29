import SectorStripTest

/-!
# Representing a stationary test by a row of projected words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)

variable {χ ψ : Packet → ℂ} {S : Sectors A φ R₀ m} {i j : Fin m}
variable {V₀ : Fin m → E}

lemma rows (p : Scalar l r) (g : Theory l A φ) (x : E) (h : invariant A x) :
    ∃ (n : ℕ) (_ : 0 < n) (W : Fin n → StateWord) (u : Fin n → ℂ),
      FourStrip.linear u (fun i => vacuumPart A (φ (W i))) = x := by
  obtain ⟨d,o,_⟩ := FourStrip.dimension p g
  haveI := d
  let m := Module.finrank ℂ (fixedSpace A)
  obtain ⟨W,w⟩ := Inertia.selection g (show m ≤ Module.finrank ℂ (fixedSpace A) from le_rfl)
  let V (i) := vacuumPart A (φ (W i))
  have s : Submodule.span ℂ (Set.range V) ≤ fixedSpace A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (fixed_iff _).mpr (vac_fixed _ _)
  have j := Submodule.eq_of_le_of_finrank_eq s ((finrank_span_eq_card w).trans (Fintype.card_fin m))
  have a : x ∈ Submodule.span ℂ (Set.range V) := j.symm ▸ (fixed_iff _).mpr h
  exact ⟨m,o,W,(Submodule.mem_span_range_iff_exists_fun ℂ).mp a⟩

lemma row_read {u : Fin n → ℂ} {W : Fin n → StateWord} {x : E}
    (h : FourStrip.linear u (fun i => vacuumPart A (φ (W i))) = x) (B : E →L[ℂ] E) :
    simple (fun _ => u) (fixedRead A φ B W) = fun _ _ => ⟪x,B x⟫_ℂ := by
  funext i j
  rw [← h]
  have e : B (FourStrip.linear u (fun i => vacuumPart A (φ (W i)))) =
      FourStrip.linear u (fun i => B (vacuumPart A (φ (W i)))) := by
    simp only [FourStrip.linear,map_sum,map_smul]
  rw [e,inner_linear]
  rfl

lemma row_plain {u : Fin n → ℂ} {W : Fin n → StateWord} {x : E}
    (h : FourStrip.linear u (fun i => vacuumPart A (φ (W i))) = x) :
    simple (fun _ => u) (projected A φ W) = fun _ _ => ((‖x‖^2:ℝ):ℂ) := by
  have a := row_read h (ContinuousLinearMap.id ℂ E)
  change simple (fun _ => u) (projected A φ W) = (fun _ _ => ⟪x,x⟫_ℂ) at a
  rw [a,inner_self_eq_norm_sq_to_K]
  simp

lemma row_value (n : ℕ) (z : ℝ) :
    CrossTrace.matchSum (m:=n) (fun _ _ => z) (fun _ _ => z) = ((n:ℝ)*z)^2 := by
  simp [CrossTrace.matchSum];ring

#print axioms rows
#print axioms row_read
#print axioms row_plain
#print axioms row_value

end YMCS.Marked.InfiniteBox.Multiples
