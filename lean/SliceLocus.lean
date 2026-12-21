import CITransverse

/-! # The globally defined equations of a directional slice -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

variable (s : Fin (r+1) → Frame.sec M ⊤) (v : H r)

/-- The equations are imposed simultaneously in all local line frames. -/
def locus : Set X :=
  {x | ∀ (W : Opens X) (a : Frame M W), x ∈ W → ∀ j : Fin r,
    components s a x j.succ = v j * components s a x 0}

def constraints (a : Frame M W) (x : X) : H r :=
  fun j => components s a x j.succ - v j * components s a x 0

theorem mem_locus (a : Frame M W) (hx : x ∈ W) :
    x ∈ locus s v ↔ ∀ j : Fin r, components s a x j.succ = v j * components s a x 0 := by
  refine ⟨fun h => h W a hx,?_⟩
  intro h V b hb j
  rw [components_change s b a hb hx]
  simp only [Pi.smul_apply,smul_eq_mul,h j]
  ring

theorem mem_locus_iff (a : Frame M W) (hx : x ∈ W) :
    x ∈ locus s v ↔ constraints s v a x = 0 := by
  rw [mem_locus s v a hx,funext_iff]
  simp only [constraints,Pi.zero_apply,sub_eq_zero]

theorem constraints_good (a : Frame M W) (hx : x ∈ W) :
    AX.Good (constraints s v a) x := by
  have h := (analyticAt_pi_iff (f := fun l z =>
    components s a ((AX.chart x).e.symm z) l)).mp (components_good s a hx)
  apply (analyticAt_pi_iff (f := fun j z =>
    constraints s v a ((AX.chart x).e.symm z) j)).mpr
  exact fun j => (h j.succ).sub (analyticAt_const.mul (h 0))

theorem slice_frame (hM : Modules.Invertible M) (x : X) :
    ∃ W : Opens X, x ∈ W ∧ Nonempty (Frame M W) := by
  let b := (RankDescent.Frames.ofRank hM).line
  obtain ⟨a,ha⟩ := FlatLine.covers (X := AX.object) b x
  exact ⟨_,ha,⟨b.frame a⟩⟩

theorem closed_locus (hM : Modules.Invertible M) : IsClosed (locus s v) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame hM x
  have hn : constraints s v a x ≠ 0 := mt (mem_locus_iff s v a hw).mpr hx
  filter_upwards [W.isOpen.eventually_mem hw,
    (constraints_good s v a hw).continuousAt.eventually_ne hn] with y hy hne
  exact mt (mem_locus_iff s v a hy).mp hne

theorem compact_locus [CompactSpace X] (hM : Modules.Invertible M) :
    IsCompact (locus s v) := (closed_locus s v hM).isCompact

def Regular (bx : AX.Pure N) (s : Fin (r+1) → Frame.sec M ⊤) (v : H r) : Prop :=
  ∀ x ∈ locus s v, ∀ (W : Opens X) (a : Frame M W), x ∈ W →
    Function.Surjective (fderiv ℂ (constraints s v a ∘ (bx.coord x).symm) (bx.coord x x))

def branch [Nonempty Y] (i : A.object ⟶ AX.object) (s : Fin (r+1) → Frame.sec M ⊤) (v : H r) :
    Set X :=
  connectedComponentIn (locus s v) (i.val.base (Classical.arbitrary Y))

end KT3.CI
end
#print axioms KT3.CI.mem_locus
#print axioms KT3.CI.mem_locus_iff
#print axioms KT3.CI.constraints_good
#print axioms KT3.CI.slice_frame
#print axioms KT3.CI.closed_locus
#print axioms KT3.CI.compact_locus
