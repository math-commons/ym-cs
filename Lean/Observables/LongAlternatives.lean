import LongBand

/-!
# A split sector either stays flat or contains an exponentially small positive energy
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

lemma BandAt.beyond (a : BandAt W f d T z C μ) (u : Flat W d) : Stress.Beyond W (μ/2) := by
  intro i e
  have v : d ≤ i := le_of_not_gt fun p => e.2.ne (u i p)
  exact a.split.2 i v e.1

lemma BandAt.small (a : BandAt W f d T z C μ) (u : ¬ Flat W d) :
    ∃ i < d, Stress.Excited W i ∧ 0 < Stress.jump W i ∧
      Stress.jump W i*T ≤ 2*√(108*C)*exp (-(μ/2)*T) := by
  unfold Flat at u
  push Not at u
  obtain ⟨i,y,r⟩ := u
  obtain ⟨h,v⟩ := spread a.split a.rank a.coeff y
  have e : Stress.Excited W i := ⟨h,lt_of_le_of_ne (a.list.2.1 (Nat.zero_le _)) r⟩
  exact ⟨i,y,e,Stress.jump_pos e,v⟩

theorem BandAt.flat_of_beyond (a : BandAt W f d T z C μ) (u : Stress.Beyond W σ)
    (b : 2*√(108*C)*exp (-(μ/2)*T) < σ*T) : Flat W d := by
  by_contra h
  obtain ⟨_,_,e,_,y⟩ := a.small h
  exact b.not_ge ((mul_le_mul_of_nonneg_right (u _ e) a.pos.le).trans y)

lemma BandAt.control (a : BandAt W f d T z C μ) (q : 0 ≤ γ) :
    Stress.heatMass f W T ≤ d+7*(allowance C*exp (-(μ/2-γ)*T)) := by
  have i := a.rate
  have b := a.coeff
  have y : 0 < allowance C := by unfold allowance; positivity
  refine a.mass.trans (by
    gcongr
    · unfold allowance; exact le_add_of_nonneg_right (by positivity)
    · exact a.pos.le
    · linarith)

theorem BandAt.price (a : BandAt W (fun t => Stress.rect Z₀ t X Y) d T (z*(X*Y)) C μ)
    (x : 0 < X) (y : 0 < Y) (q : 0 ≤ γ) (b : allowance C * exp (-(μ/2-γ)*T) ≤ 1/2)
    (v : 0 ≤ u) (w : Flat W d ∨ T+u ≤ T*exp (γ*T)) :
    LengthChange.factor Z₀ X Y T (T+u+u) ≤ 16*(allowance C*exp (-(μ/2-γ)*T)) := by
  have c : 0 ≤ allowance C * exp (-(μ/2-γ)*T) := by
    have := a.coeff
    unfold allowance
    positivity
  have y₁ : Retained W d (T+u) (allowance C * exp (-(μ/2-γ)*T)) := by
    rcases w with w|w
    · exact w.retained a.list _ c
    exact window a.split a.rank a.coeff a.pos (add_pos_of_pos_of_nonneg a.pos v) w
  exact y₁.price a.list x y a.rank a.pos v b c (a.control q)

#print axioms BandAt.beyond
#print axioms BandAt.small
#print axioms BandAt.flat_of_beyond
#print axioms BandAt.control
#print axioms BandAt.price

end YMCS.Marked.InfiniteBox.Cylinder
