import SpectralValues

/-!
# The only short-gap data required are the same centered product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1} {u v : ℝ}

variable {G : Ultrafilter α}
variable {F I : Finset (Fin n) → ℝ → ℂ}


def ShortValues (k : ℤ) (P : Fin n → Label) (X : Samples n) (m δ : ℝ) :=
  ∀ r, 0 < r → r < δ → LocalValue k P (retime X (m+r))

theorem curves_agree {H' : Filter α} [H.NeBot] [H'.NeBot]
    {T' M' : Arm w H'} (h : X.1 ∈ sizes) (p : 0 < ρ)
    (z : Tendsto w H (approach thermalNode X.1))
    (z' : Tendsto w H' (approach thermalNode X.1))
    (a : Curves k X ρ P T (sideArm h z 0) (sideArm h z 1) M F)
    (a' : Curves k X ρ P T' (sideArm h z' 0) (sideArm h z' 1) M' I)
    (e : M.size = M'.size) (l : ∀ i, stamp X i ≤ M.size)
    (v : ShortValues k P X M.size (2*ρ)) :
    ∀ r, 0 < r → recenter F r = recenter I r := by
  apply Fractional.unique a.fractional a'.fractional (show 0 < 2*ρ by positivity)
  intro r g d
  obtain ⟨c,m⟩ := v r g d
  have u : ∀ i, stamp X i < M.size + r := fun i => (l i).trans_lt (lt_add_of_pos_right _ g)
  refine (a.short h p z g u m).trans (Eq.symm ?_)
  rw [e] at u m
  exact a'.short h p z' g u m

theorem local_extension [H.NeBot]
    (c : SliceControl k) (h : X ∈ separated n) (l : 1 ≤ n)
    (p : 0 < ρ) (s : IsSplit X ρ) (g : X.1 2 ≤ t)
    (a : ShortValues k P X (X.1 2-2*ρ) (2*ρ))
    {y : Marks o n} (v : y.Approaches H (retime X t)) :
    ∃ z, Tendsto (localRead k P ∘ y.obs) H (𝓝 z) := by
  have q := y.thermal v
  obtain ⟨w,z,e⟩ := short_source (X:=X) (t:=t) h.1 q
  have u : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,l⟩⟩
  obtain ⟨M,r,d⟩ := occupied_arm h p s u z
  have b (G : Ultrafilter α) (i : (G:Filter α) ≤ H) : ∃ F, Curves k X ρ P
      (sideArm h.1 (z.mono_left i) 2) (sideArm h.1 (z.mono_left i) 0)
      (sideArm h.1 (z.mono_left i) 1) (restrictArm i M) F :=
    curves_cluster fun S => (slab_control c h p s u z d P S).restrict i
  have j := Ultrafilter.of_le H
  obtain ⟨F,f⟩ := b _ j
  have m : M.size < t := by linarith only [r,p,g]
  refine ⟨recenter F (t-M.size),?_⟩
  rw [tendsto_iff_ultrafilter]
  intro D i
  obtain ⟨I,a'⟩ := b D i
  have x : ∀ i, stamp X i ≤ M.size := by
    intro i
    linarith only [split_clearance s i,r,p]
  rw [← r] at a
  rw [curves_agree h.1 p (z.mono_left j) (z.mono_left i) f a' rfl x a _ (sub_pos.mpr m)]
  exact a'.long c h p (z.mono_left i) g m e (y:=y) (Tendsto.mono_left v i)

theorem local_prolong (c : SliceControl k) (h : X ∈ separated n) (l : 1 ≤ n)
    (g : X.1 2 ≤ t)
    (a : ∀ r, 0 < r → (∀ i, stamp X i < r) → r < X.1 2 → LocalValue k P (retime X r)) :
    LocalValue k P (retime X t) := by
  obtain ⟨ρ,p,s⟩ := choose_split (X:=X) h.1
  have m : ShortValues k P X (X.1 2-2*ρ) (2*ρ) := by
    intro r q u
    have v (i : Fin n) : stamp X i < X.1 2-2*ρ+r := by
      linarith only [p,split_clearance s i,q]
    exact a _ ((stamp_nn h.1 ⟨0,l⟩).trans_lt (v _)) v (by linarith only [u])
  let H := approach (fieldNode (R:=1)) (retime X t)
  have f := retime_separated h ((h.1 2).trans_le g) (fun i => (stamp_lt h.1 i).trans_le g)
  haveI : H.NeBot := field_samples one_pos _ f
  let y : Marks (Observation.grid : Observation 1 n → Mesh 1) n :=
    ⟨Observation.node,Observation.turns⟩
  exact local_extension (H:=H) c h l p s g m (y:=y) tendsto_id

#print axioms curves_agree
#print axioms local_extension
#print axioms local_prolong

end YMCS.Marked.XJ.Match.GapContinuation
