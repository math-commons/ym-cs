import CylTestMesh

/-!
# Exact cutoff criterion for a nonzero cylinder excitation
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

def Pass (l d : ℕ) (θ : ℝ) (x : Word S) (n : ℕ) :=
  Prepared x n θ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ᶠ w in BoxControl.fine, δ ≤ meshPoints l d θ x n w

def Certified (S : Base) (l d : ℕ) :=
  ∃ (x : Word S) (n : ℕ) (θ : ℝ), Pass l d θ x n

theorem pass_iff {x : Word S} (f : Replicas.Profile l Z₀) :
    Pass l d θ x n ↔ Prepared x n θ ∧ 0 < points Z₀ l d θ x n := by
  haveI := BoxControl.fine_live
  constructor
  · rintro ⟨r,δ,v,u⟩
    refine ⟨r,v.trans_le ?_⟩
    by_contra! e
    obtain ⟨w,a,b⟩ := (u.and_eventually ((meshPoints_limit f d r).eventually (gt_mem_nhds e))).exists
    exact b.not_ge a
  rintro ⟨r,v⟩
  obtain ⟨δ,b,e⟩ := exists_between v
  exact ⟨r,δ,b,(((meshPoints_limit f d r).eventually
    (lt_mem_nhds e)).mono fun _ t => t.le).frequently⟩

theorem certified_iff (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) (a : Flat W d) (p : 0 < d) :
    Certified S l d ↔ Stress.Edge W d ∧ Survives S l := by
  rw [Certified,← passes_iff f h a p]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => pass_iff f

theorem test_at_one (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) :
    Certified S l 1 ↔ W 1 < W 0 ∧ Survives S l := by
  rw [certified_iff f h (Flat.one W) one_pos]
  exact ⟨fun b => ⟨b.1.2.1,b.2⟩,fun b => ⟨⟨one_pos,b.1,Flat.one W⟩,b.2⟩⟩

theorem excitation_iff (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) :
    Survives S l ↔ ∃ d : ℕ, 0 < d ∧ Flat W d ∧ Certified S l d := by
  constructor
  · intro b
    obtain ⟨d,m⟩ := Stress.edge_exists h
    exact ⟨d,m.1,m.2.2,(certified_iff f h m.2.2 m.1).mpr ⟨m,b⟩⟩
  rintro ⟨_,p,a,u⟩
  exact ((certified_iff f h a p).mp u).2

#print axioms pass_iff
#print axioms certified_iff
#print axioms test_at_one
#print axioms excitation_iff

end YMCS.Marked.InfiniteBox.Cylinder
