import DPLowerMembers

/-! # §2.2. A restricted defining section cuts out the next intersection -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry

variable {T : Stage} {r d : ℕ} {S : Set T.X}
    {s : Fin (r+1) → sec T.L.sheaf ⊤}

def Member.iso (B : Member T S d) : B.V.L.sheaf ≅ FlatIdeal.pull B.incl T.L.sheaf := by
  apply Classical.choice
  apply (class_eq_iff B.V.L.rank (FramePullback.invertible (ringed B.incl) T.L.rank)).mp
  exact B.line.symm.trans (Intersection.restrict_apply B.incl T.L.rank)

def Member.restrict (B : Member T S d) (v : sec T.L.sheaf ⊤) : sec B.V.L.sheaf ⊤ :=
  B.iso.inv.val.app (op ⊤) (PullbackStalk.pullSection (ringed B.incl) T.L.sheaf ⊤ v)

theorem Member.hom_restrict (B : Member T S d) (v : sec T.L.sheaf ⊤) :
    B.iso.hom.val.app (op ⊤) (B.restrict v) =
      PullbackStalk.pullSection (ringed B.incl) T.L.sheaf ⊤ v := by
  change (B.iso.inv ≫ B.iso.hom).val.app (op ⊤)
    (PullbackStalk.pullSection (ringed B.incl) T.L.sheaf ⊤ v) = _
  rw [Iso.inv_hom_id]
  rfl

def Member.along (B : Member T S d) {W : Opens T.X} (a : Frame T.L.sheaf W) :
    Frame B.V.L.sheaf (FlatIdeal.pre B.incl W) :=
  CLPT.BundleFrame.move B.iso (FlatIdeal.along B.incl a)

theorem Member.value (B : Member T S d) (j : Fin (r+1)) {W : Opens T.X}
    (a : Frame T.L.sheaf W) {y : B.V.X} (hy : B.incl.val.base y ∈ W) :
    components (fun _ : Fin 1 => B.restrict (s j)) (B.along a) y =
      fun _ => components s a (B.incl.val.base y) j := by
  funext k
  let u : Fin 1 → sec T.L.sheaf ⊤ := fun _ => s j
  let v : Fin 1 → sec B.V.L.sheaf ⊤ := fun _ => B.restrict (s j)
  have he : components (pullFirst B.incl u) (FlatIdeal.along B.incl a) y 0 =
      components s a (B.incl.val.base y) j := first_eval B.incl u a hy 0
  refine Eq.trans ?_ he
  let z : FlatIdeal.pre B.incl W := ⟨y,hy⟩
  rw [show components v (B.along a) y k = _ from components_val v (B.along a) le_rfl z k,
    show components (pullFirst B.incl u) (FlatIdeal.along B.incl a) y 0 = _ from
      components_val (pullFirst B.incl u) (FlatIdeal.along B.incl a) le_rfl z 0]
  have hr := CLPT.res_apply B.iso.hom (show FlatIdeal.pre B.incl W ≤ ⊤ from le_top)
    (B.restrict (s j))
  rw [B.hom_restrict] at hr
  exact congrArg (fun w => B.V.A.object.value z (val (FlatIdeal.along B.incl a) le_rfl w)) hr.symm

/-- Intrinsic transversality on the preceding smooth intersection:
the differential in a frame of the original polarization is onto. -/
def Member.Transverse (B : Member T S d) (s : Fin (r+1) → sec T.L.sheaf ⊤)
    (j : Fin (r+1)) : Prop :=
  ∀ x : B.V.X, B.incl.val.base x ∈ Strict.zeroSet s j →
    ∃ (W : Opens T.X) (a : Frame T.L.sheaf W), B.incl.val.base x ∈ W ∧
      Function.Surjective (fderiv ℂ ((fun y (_ : Fin 1) =>
        components s a (B.incl.val.base y) j) ∘ (B.b.coord x).symm) (B.b.coord x x))

theorem Member.contains (B : Member T S d) (x : B.V.X) : B.incl.val.base x ∈ S :=
  Eq.mp (congrArg (fun K : Set T.X => B.incl.val.base x ∈ K) B.image_eq)
    (show B.incl.val.base x ∈ Set.range (show B.V.X → T.X from B.incl.val.base)
    from ⟨x,rfl⟩)

theorem Member.cut_exists (j : Fin (r+1)) (A : Member T (partialZero s j.val) (j.val+1))
    (B : Member T (partialZero s (j.val+1)) (j.val+2)) (h : B.Transverse s j) :
    ∃ C : Cut A.V B.V (j.val+1), C.i ≫ B.incl = A.incl := by
  obtain ⟨i,hi,he⟩ := B.factor A.incl A.closed
    (fun y => ((partial_next s j _).mp (A.contains y)).1)
  have co (y : A.V.X) : B.incl.val.base (i.val.base y) = A.incl.val.base y :=
    congrArg (fun f : A.V.A.object ⟶ T.A.object => f.val.base y) he
  refine ⟨⟨i,hi,B.t2,B.countable,A.b,B.b,B.restrict (s j),?_,?_,?_⟩,he⟩
  · intro y
    let x : B.V.X := i.val.base y
    have hz : B.incl.val.base x ∈ Strict.zeroSet s j := by
      rw [show B.incl.val.base x = _ from co y]
      exact ((partial_next s j _).mp (A.contains y)).2
    obtain ⟨W,a,hw,ha⟩ := h x hz
    refine ⟨_,B.along a,hw,?_,?_⟩
    · rw [B.value (s := s) j a hw,(Strict.zero_iff s a hw j).mp hz]
      rfl
    · have eq : components (fun _ : Fin 1 => B.restrict (s j)) (B.along a) ∘
          (B.b.coord x).symm =ᶠ[𝓝 (B.b.coord x x)]
          (fun z (_ : Fin 1) => components s a (B.incl.val.base z) j) ∘ (B.b.coord x).symm := by
        filter_upwards [((B.b.coord x).tendsto_symm (B.b.mem x)).eventually
          (B.incl.val.base.hom.continuous.continuousAt.eventually
            (W.isOpen.eventually_mem hw))] with z hz'
        exact B.value (s := s) j a hz'
      rwa [eq.fderiv_eq]
  · intro x U e hu hu0
    obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank (B.incl.val.base x)
    have hz : B.incl.val.base x ∈ Strict.zeroSet s j := by
      apply (Strict.zero_iff s a hw j).mpr
      have eq := (B.value (s := s) j a hw).symm
      rw [components_change _ _ e (show x ∈ FlatIdeal.pre B.incl W from hw) hu,
        hu0,smul_zero] at eq
      exact congrFun eq 0
    have hy := (partial_next s j _).mpr ⟨B.contains x,hz⟩
    rw [← A.image_eq] at hy
    obtain ⟨y,hy⟩ := hy
    exact ⟨y,B.closed.closed.injective ((co y).trans hy)⟩
  · rw [← B.line,← Intersection.restrict_comp,he,A.line]

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Member.hom_restrict
#print axioms KT3.CI.DP.Down.Member.value
#print axioms KT3.CI.DP.Down.Member.contains
#print axioms KT3.CI.DP.Down.Member.cut_exists
