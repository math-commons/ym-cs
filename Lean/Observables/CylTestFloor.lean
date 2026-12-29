import CylTestPass

/-!
# Detecting the ground multiplicity from a one-sided unmarked test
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

def Floor (S : Base) (l d : ℕ) :=
  ∃ᶠ n : ℕ in atTop, ∃ᶠ w in BoxControl.fine, (d:ℝ) - 1/2 ≤ meshRank S l n w

lemma floor_iff (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) (m : Stress.Edge W r) :
    Floor S l d ↔ d ≤ r := by
  haveI := BoxControl.fine_live
  constructor
  · intro w
    by_contra! e
    have b : (r:ℝ) < d-1/2 := by
      linarith only [show (r:ℝ)+1 ≤ d by exact_mod_cast e]
    have z := (rankAt_tends (S:=S) h m).eventually (gt_mem_nhds b)
    obtain ⟨n,u,q,v⟩ := (w.and_eventually ((eventually_gt_atTop 0).and z)).exists
    obtain ⟨_,y,t⟩ := (u.and_eventually ((meshRank_limit S f q).eventually (gt_mem_nhds v))).exists
    exact t.not_ge y
  intro p
  have b : (d:ℝ)-1/2 < r := by linarith only [show (d:ℝ) ≤ r by exact_mod_cast p]
  have z := (rankAt_tends (S:=S) h m).eventually (lt_mem_nhds b)
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop 0,z] with n q v
  exact (((meshRank_limit S f q).eventually (lt_mem_nhds v)).mono fun _ x => x.le).frequently

theorem block_iff (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) :
    Floor S l d ↔ Flat W d := by
  obtain ⟨r,m⟩ := Stress.edge_exists h
  rw [floor_iff f h m]
  exact ⟨fun p i e => m.2.2 i (e.trans_le p),fun a =>
    le_of_not_gt fun e => m.2.1.ne (a r e)⟩

def Evidence (S : Base) (l : ℕ) := ∃ d, 0 < d ∧ Floor S l d ∧ Certified S l d

theorem evidence_iff (S : Base) (l : ℕ) : Evidence S l ↔ Survives S l := by
  obtain ⟨Z₀,k,f⟩ := Stress.actual (l:ℤ)
  obtain ⟨W,h⟩ := k.trace.lists S.px S.py
  rw [Evidence,excitation_iff (S:=S) f h]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => block_iff f h

#print axioms floor_iff
#print axioms block_iff
#print axioms evidence_iff

end YMCS.Marked.InfiniteBox.Cylinder
