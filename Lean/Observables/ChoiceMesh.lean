import ChoiceRaw

/-!
# A common mesh for the original, extended and paired words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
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
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

def readBox (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (x : StateWord) :=
  Cylinder.value G l x.data w

def readPair (l : ℕ) (L : Period) (x y : StateWord) :=
  FourStrip.pairValue l L x.data y.data

lemma sum_limit {Q : ι → StateWord → ℂ} {g : StateWord → ℂ}
    (c : Fin m → ℂ) (h : ∀ i, Tendsto (fun w => Q w (R i)) J (𝓝 (g (R i)))) :
    Tendsto (fun w => sumAt c R (Q w)) J (𝓝 (sumAt c R g)) :=
  tendsto_finsetSum _ fun i _ => (h i).const_mul _

lemma pair_limit (A B D : Beam) (l : ℕ) (c : Fin m → ℂ)
    (h : ∀ i j, Clear (pair (R i).data (R j).data) (cell D.size A.size B.size)) :
    Tendsto (fun w => testAt c R (pairAt (box A B D w) w l)) BoxControl.fine
      (𝓝 (testAt c R (readPair l (cell D.size A.size B.size)))) := by
  refine (Complex.continuous_re.tendsto _).comp
    (FourStrip.contract_limit (U:=fun i j => readPair l (cell D.size A.size B.size) (R i) (R j)) (Z:=fun w i j => pairAt (box A B D w) w l (R i) (R j)) c c ?_)
  intro i j
  exact FourStrip.read_limit (G:=rectangle D A B) (X:=round (R i).data)
    (Y:=round (R j).data) l (h i j) (rect_limit D A B BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) (round_tracks _) (round_tracks _)

lemma mesh (A B : Beam) (l : ℕ) (c : Fin m → ℂ)
    (h : ∀ i, Cylinder.Fits (R i).data n) (q : 0 < n) (p : 0 < u) :
    ∀ᶠ w in BoxControl.fine, ‖sumAt c R (readBox (rectangle (longer q p) A B) l w) -
      sumAt c R (readBox (rectangle (arm q) A B) l w)‖^2 ≤
      testAt c R (pairAt (box A B (arm q) w) w l) * InfiniteBox.price l A B n u w := by
  filter_upwards [eventually_all.mpr fun i => (h i).margin q A B,
    eventually_all.mpr fun i => (h i).align q A B u] with w a b
  have j : readBox (rectangle (longer q p) A B) l w =
      wordAt (rect (A.len w) (B.len w) (cut w n) (outer n u w)) w l := by
    funext x
    change Torus.moment w.a (beta 1 w.a) l w.ref x.data.labels
      (lattice (dim (slots (tag n u) w) (A.len w) (B.len w)) (round x.data) w) = _
    rw [outer_eq]
    rfl
  rw [j]
  exact lattice_bound (R:=R) (r:=cut w n) w l b a c

#print axioms sum_limit
#print axioms pair_limit
#print axioms mesh

end YMCS.Marked.InfiniteBox.Choice
