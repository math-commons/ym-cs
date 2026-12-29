import MassEnvelope

/-!
# Three readings at each step give a monotone estimate of a visible energy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

def probe (l n : ℕ) :=
  ray l diagonal (n+1) - ray l diagonal (n+2) + ray l mixed (n+1)

lemma read_ray (g : Theory l A φ) (p : Label) (n : ℕ) :
    ray l p (n+1) = ‖A.T n (φ (onePoint p))‖^2 := by
  have v : (1:ℝ) ≤ n+1 := by simp
  have y : (⟨(n:ℝ)+1-1,sub_nonneg.mpr v⟩:ℝ≥0) = n := by
    apply NNReal.eq
    change (n:ℝ)+1-1 = (n:ℝ)
    ring
  rw [Elementary.ray,upright_shift g p v,y]
  rfl

lemma probe_eq (g : Theory l A φ) :
    probe l = orbit A (φ (onePoint diagonal)) (φ (onePoint mixed)) := by
  funext n
  rw [probe,read_ray g diagonal,read_ray g mixed,show (n:ℝ)+2 = ↑(n+1:ℕ)+1 by push_cast;ring,
    read_ray g,orbit,form,Nat.cast_succ,add_comm (n:ℝ≥0),A.law]

theorem probe_curve (s : Scalar l r) (h : Survives l) : Curve (probe l) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  have v := (three_iff s).mp h
  rw [score_eq g] at v
  rw [probe_eq g]
  exact orbit_curve g _ _ v

theorem probe_bound (s : Scalar l r) (a : 0 < μ) (d : Decay l μ) :
    BoundedAt (probe l) μ := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [probe_eq g]
  exact orbit_bound ((g.gap μ a).mpr d) _ _
    (off_excited s g (p₀:=mixed) (by unfold Off; decide) (u:=clock 1) one_pos)

theorem probe_estimate (s : Scalar l r) (h : Survives l) (a : 0 < μ) (d : Decay l μ) :
    μ ≤ edge (probe l) ∧ Antitone (effective (probe l)) ∧
    Tendsto (effective (probe l)) atTop (𝓝 (edge (probe l))) ∧
    ∀ n, probe l n ≤ exp (-(n:ℝ)*edge (probe l))^2 * probe l 0 := by
  have q := probe_curve s h
  have b := probe_bound s a d
  exact ⟨(q.optimal b).mp b,q.decreases,q.converges b,q.from_steps
    (q.all ((q.optimal b).mpr le_rfl))⟩

#print axioms read_ray
#print axioms probe_eq
#print axioms probe_curve
#print axioms probe_bound
#print axioms probe_estimate

end YMCS.Marked.InfiniteBox.Mass
