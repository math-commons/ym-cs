import CylinderDecay

/-!
# A common positive gap on the full cylinder state space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

def Gapped (S : Base) (l : ℕ) (μ : ℝ) :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : CommonTime.Flow E} {φ : Word S → E}, Theory l F φ → CommonTime.Gap F μ

lemma Decay.gap (h : Decay S l μ) (v : 0 < μ) : Gapped S l μ :=
  fun t => (t.criterion _ v).mpr h

theorem from_spectrum (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W)
    (v : 0 < μ) (p : Stress.Beyond W μ) :
    Returns l S.x S.y (μ/2) ∧ Decay S l μ ∧ Gapped S l μ := by
  obtain ⟨d,m⟩ := Stress.edge_exists h
  obtain ⟨C,b,c⟩ := cool S.px S.py h m p
  have g := Cooling.decay (S:=S) c f m.1 v b
  exact ⟨c.returns f S.px S.py m.1 v b,g,g.gap v⟩

/-- The common exponent may depend on the base. Activity is a separate test. -/
theorem cylinder (l : ℕ) (S : Base) :
    Constructed S l ∧ ∃ μ, 0 < μ ∧ Returns l S.x S.y (μ/2) ∧ Decay S l μ ∧ Gapped S l μ := by
  obtain ⟨Z₀,h,j⟩ := Stress.actual (l:ℤ)
  obtain ⟨W,b⟩ := h.trace.lists S.px S.py
  obtain ⟨μ,u,v⟩ := Stress.positive_separation b
  exact ⟨construct S l,_,u,from_spectrum j b u v⟩

#print axioms Decay.gap
#print axioms from_spectrum
#print axioms cylinder

end YMCS.Marked.InfiniteBox.Cylinder
