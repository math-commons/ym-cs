import LatticeSharpGrid

/-!
# Passing a uniform dyadic heat bound through the continuum limit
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

open Discrete (bind_limit from_bind eventually_clear moving_all)
variable {Y₀ : ι → Locations m} {ξ : Locations m} {S : Base}
open ThermalBound (Scalar)
open Discrete (width_tracks scale_tracks scale_eq width_large)
open Five.Exterior.Slab.AlongTime.Lattice (width StrictStart strict_late GridRate)
variable {L₁ R : ℝ} {D₁ : Beam}

def dyadic (p : 0 < L₁) (i : ℕ) : Beam :=
  ⟨fun w => Discrete.scale (Discrete.initial id L₁ w) i,fun _ => width_large _,
   2^i*L₁,by positivity,scale_tracks (G:=id) BoxControl.shrinks p i⟩

lemma earlier (h : A.size < B.size) : ∀ᶠ w in BoxControl.fine, A.len w ≤ B.len w := by
  have a : Tendsto (fun w : Mesh 1 => w.a*A.len w) BoxControl.fine (𝓝 A.size) := A.reaches
  have b : Tendsto (fun w : Mesh 1 => w.a*B.len w) BoxControl.fine (𝓝 B.size) := B.reaches
  filter_upwards [a.eventually_lt b h] with w y
  exact_mod_cast (mul_le_mul_iff_right₀ w.pos).mp y.le

theorem sharp_heat (h : StrictStart Z₀ L₁ (ρ*L₁)) (f : Replicas.Profile l Z₀)
    (sp : Spectrum (Stress.rect Z₀)) (A B : Beam)
    (p : L₁ < A.size) (q : L₁ < B.size) (a : A.size < 2^i*L₁) (b : B.size < 2^i*L₁) :
    Stress.heatMass (Stress.slice Z₀ A.size B.size) (sp.L A.size B.size) (2^i*L₁) ≤
      1 + exp (-ρ*(2^i*L₁)) := by
  let d : Beam := dyadic h.1 i
  let g : Beam := ⟨fun w => Slab.AlongTime.Lattice.width (Discrete.initial id L₁ w),fun _ => width_large _,
    L₁,h.1,width_tracks (G:=id) BoxControl.shrinks h.1⟩
  have o := h.begin_at f (G:=id) BoxControl.shrinks (N:=g.len) g.reaches
  haveI := BoxControl.fine_live
  apply le_of_tendsto (count_limit f sp A B d)
  filter_upwards [o,earlier (A:=g) (B:=A) p,earlier (A:=g) (B:=B) q,
    earlier (A:=A) (B:=d) a,earlier (A:=B) (B:=d) b] with w v m n x y
  have e : d.len w = 2^i*g.len w := scale_eq _ _
  rw [e] at x y ⊢
  rw [show -ρ*(2^i*L₁) = -(2^i*(ρ*L₁)) by ring]
  exact v.tail (i:=i) m n (by omega) (by omega)

#print axioms earlier
#print axioms sharp_heat

end YMCS.Marked.InfiniteBox.Cylinder
