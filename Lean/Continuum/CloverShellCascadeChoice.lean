import CloverShellCascadeReady
/-! Choose a single first transition for an actual mesh before specifying any marks. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

open YMCS.Marked YMCS.Marked.Stencil YMCS.Marked.Shell
variable {N : Shape}

open YMCS.Marked.Replicas YMCS.Marked.Shell.Unpaired
open Slice.Continuation.Combined.Axial.RegularCover
variable {q : Mesh 1} {X : Samples n} {L θ : ℝ}

structure FirstStep (l : ℕ+) (τ : ℝ) (k : ℤ) (K r ε c : ℝ) (q : Mesh 1) where
  box : Shape
  shape : q.sides = fine l box
  win : Window l box
  covers : Includes win (cooling l q)
  located : Located win τ (cooling l q) ε k c K r

def Supply (l : ℕ+) (τ : ℝ) (k : ℤ) (K r ε c : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℝ in atTop, Access l τ k K r ε c δ B

lemma first_available {P : Period} (f : P ∈ sizes) (t : Supply l τ k K r ε c) :
    ∀ᶠ q : Mesh 1 in approach thermalNode P, (∀ i, l.val ∣ (q.sides i).val) →
      Nonempty (FirstStep l τ k K r ε c q) := by
  obtain ⟨δ,p,w⟩ := floor_limit f tendsto_id
  filter_upwards [w,(cool_limit l).eventually (t δ p)] with q h a d
  let M : Shape := fun i => ⟨(q.sides i).val / l.val,
    Nat.div_pos (Nat.le_of_dvd (q.sides i).property (d i)) l.property⟩
  have e : q.sides = fine l M := by
    funext i
    exact PNat.eq (Nat.mul_div_cancel' (d i)).symm
  have v : SideFloor δ (l.val*cooling l q) (fine l M) := by
    rw [← e,cooling_eq]
    exact h
  obtain ⟨D,j,u⟩ := a v
  exact ⟨M,e,D,j,u⟩

lemma on_lattice (m : 1 < l.val) (v : 0 < θ) (h : X ∈ separated n)
    (w : Supply l τ k K r ε c) :
    ∀ᶠ o in strideNode (blockPower l.val θ) univ X,
      Nonempty (FirstStep l τ k K r ε c o.grid) := by
  let G := strideNode (blockPower l.val θ) univ X
  have x := (grid_tends X).mono_left (stride_le (blockPower l.val θ) univ X)
  filter_upwards [x.eventually (first_available (P := X.1) h.1 w),
    x.eventually ((depth_grows m v X.1).eventually (eventually_ge_atTop 1)),
    on_stride (tendsto_id : Tendsto id G (strideNode (blockPower l.val θ) univ X))]
    with o a b d
  exact a fun i => dvd_trans (dvd_pow_self _ (show gridDepth l.val θ o.grid ≠ 0 by omega))
    (d i (mem_univ i))

end
end YMCS.Torus.Vacuum.Comparison
