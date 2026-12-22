import DPStrictAway
/-! # §2.1. Local equations for the entire strict transform of the curve

All dimensions in the ambient differential are computed using the
admitted charts of the actual ANNS point blow-up. -/

open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed Descent

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {r : ℕ} {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin r → Descent.Frame.sec M ⊤} {W : Opens X} {x : X}

variable [T1Space X] {q : Y}

def LocalEquations (c : Center AX (i.val.base q) r)
    (s : Fin r → Descent.Frame.sec M ⊤) (z : c.space) : Prop :=
  ∃ v : c.space → H r,
    c.atlas.Good v z ∧
    (∀ᶠ y in 𝓝 z, ∀ j, y ∈ transform c (zeroSet s j) ↔ v y j = 0) ∧
    ∀ (m : ℕ) (d : OpenPartialHomeomorph c.space (H m)),
      c.atlas.Admits ⟨m,d⟩ → z ∈ d.source →
        Function.Surjective (fderiv ℂ (v ∘ d.symm) (d z))

theorem local_equations (bx : AX.Pure (1+r)) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (hM : Modules.Invertible M)
    (c : Center AX (i.val.base q) r) (e : ProjectiveAtlas.Frame (H (r+1)) r)
    (a : Descent.Frame M W) (hW : c.e.source ⊆ (W : Set X))
    (hw : Adapted c e (components s a))
    {z : c.space} (h : z ∈ transform c (Set.range (show Y → X from i.val.base))) :
    LocalEquations c s z := by
  by_cases hp : c.proj z ≠ i.val.base q
  · have hc : IsClosed (Set.range (show Y → X from i.val.base)) := by
      rw [← zero_image bx hM tr hz]
      exact isClosed_iInter (zero_closed s)
    obtain ⟨y,hy⟩ := (off_iff c hc hp).mp h
    obtain ⟨U,b,hb,_,_⟩ := tr y
    have hu : c.proj z ∈ U := hy ▸ hb
    refine ⟨components s b ∘ c.proj,(components_good s b hu).comp (c.regular z),?_,
      fun _ d hd h' => pull_surj c bx tr hp hy.symm b hu d hd h'⟩
    filter_upwards [(c.regular z).1.eventually (U.isOpen.eventually_mem hu),
      (c.regular z).1.eventually (isOpen_ne.mem_nhds hp)] with t ht ht'
    exact fun j => (off_iff c (zero_closed s j) ht').trans (zero_iff s b ht j)
  have hi : z ∈ c.inner.source := c.in_inner.mpr ((not_not.mp hp).symm ▸ c.mem)
  obtain ⟨f,hf⟩ := cover_inner c hi
  have hd (x : X) (hx : x ∈ c.e.source) := zero_iff s a (hW hx)
  rw [← zero_image bx hM tr hz] at h
  have h0 := (curve_iff c e f hw hf (shared c (D := zeroSet s) hd)).mp h
  refine ⟨equations c e f,good_equations c e f hf,?_,
    fun _ d hd' h' => transverse c e f d hd' hf h' h0⟩
  filter_upwards [(patch c f).open_source.eventually_mem hf] with t ht
  exact divisor_iff c e f hw ht hd

/-- The ANNS presentation of the blow-up can be chosen using the original
defining functions. Projection gives the biholomorphism back to the curve. -/
theorem geometry (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (1+r)) (hM : Modules.Invertible M)
    (tr : IsTransverse i bx s) (hz : NoOtherZeros i s) (q : Y) :
    let S := Set.range (show Y → X from i.val.base)
    ∃ (c : Center AX (i.val.base q) r) (l : Direction r),
      (⋂ j, transform c (zeroSet s j)) = transform c S ∧
      (∀ z, c.proj z = i.val.base q → (z ∈ transform c S ↔ z = c.exceptional l)) ∧
      (∀ z ∈ transform c S, LocalEquations c s z) ∧
      ∃ (h : IsSubmanifold AX S) (g : IsSubmanifold c.atlas (transform c S))
        (F : h.atlas.Biholo g.atlas), ∀ y, (F.e.symm y).val = c.proj y.val := by
  intro S
  obtain ⟨U,a,c,e,hU,hw⟩ := section_center bx tr q
  have hS (x : X) (hx : x ∈ c.e.source) : x ∈ S ↔ components s a x = 0 := by
    unfold S
    rw [← zero_image bx hM tr hz]
    exact shared c (D := zeroSet s) (fun _ hy => zero_iff s a (hU hy)) x hx
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  have hb : A.Embedding AX (show Y → X from i.val.base) :=
    ⟨ResidueStalks.immersion hi,he.toIsEmbedding⟩
  have h : IsSubmanifold AX S := definition_2_7.mpr ⟨he.isClosed_range,hb.equations⟩
  obtain ⟨F,_,hF⟩ := projection_iso c e hw hS h
  exact ⟨c,point e 0,section_intersection bx hM tr hz q c,
    fun _ hp => unique_above c e hw hS hp,
    fun _ h' => local_equations bx tr hz hM c e a hU hw h',
    h,smooth c e hw hS h,F,hF⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.local_equations
#print axioms KT3.CI.DP.Strict.geometry
