import RayFlip

/-!
# Positive-time evolution of a singleton and continuity in transverse position
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

lemma ray_nonneg (l : ℕ) (p : Label) (t : ℝ) : 0 ≤ ray l p t := norm_nonneg _

lemma seated_move (g : Theory l A φ) (p : Label) (b : Bool) (x : ℝ)
    (h : 0 < t₂) (j : t₂ ≤ t₃) :
    A.T ⟨t₃-t₂,sub_nonneg.mpr j⟩ (φ (seated p b x h)) =
      φ (seated p b x (h.trans_le j)) := by
  let t : ℝ≥0 := ⟨t₃-t₂,sub_nonneg.mpr j⟩
  have e : seat b x t₂ + clock t = seat b x t₃ := by
    funext k
    cases b <;> fin_cases k <;> simp [seat,clock] <;> change t₂+(t₃-t₂)=t₃ <;> ring
  rw [g.shifts.2,seated,step_point]
  change φ (point p (seat b x t₂ + clock t) _) = _
  simp only [e]
  rfl

theorem ray_decreases (g : Theory l A φ) (p : Label) (h : 0 < t₂) (j : t₂ ≤ t₃) :
    ray l p t₃ ≤ ray l p t₂ := by
  rw [ray_eq g p false 0 (h.trans_le j),ray_eq g p false 0 h,← seated_move g p false 0 h j]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.contract _ _) _

lemma overlap_origin (g : Theory l A φ) (p : Label) (b : Bool) (h : 0 < t₂) :
    overlap l p b 0 t₂ = ray l p t₂ := by
  have a := overlap_eq g p b 0 0 h
  rw [sub_zero] at a
  rw [a,ray_eq g p b 0 h]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

lemma facing_continuous (p : Label) (b : Bool) (t : ℝ) :
    Continuous (fun x => (facing p b x t).pos) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  induction i using Fin.addCases
  · simp only [facing,pair,Fin.append_left,atom]
    cases b <;> fin_cases j <;> simp [seat] <;> fun_prop
  simp only [facing,pair,Fin.append_right]
  exact continuous_const

theorem overlap_limit (s : Scalar l r) (g : Theory l A φ) (p : Label) (b : Bool)
    (h : 0 < t₂) :
    Tendsto (fun x => overlap l p b x t₂) (𝓝[>] 0) (𝓝 (ray l p t₂)) := by
  have a := (plane_continuous s (facing p b 0 t₂).labels (facing_inj p b 0 h)).tendsto.comp
    (((facing_continuous p b t₂).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  rw [← overlap_origin g p b h]
  exact (Complex.continuous_re.tendsto _).comp (a.const_mul (parity 2 p))

#print axioms ray_nonneg
#print axioms seated_move
#print axioms ray_decreases
#print axioms overlap_origin
#print axioms facing_continuous
#print axioms overlap_limit

end YMCS.Marked.InfiniteBox.Elementary
