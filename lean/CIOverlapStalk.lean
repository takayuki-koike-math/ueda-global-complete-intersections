import JetCoordinateRing

/-! # Reading a stalk in local analytic coordinates via actual representatives -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.Jet
noncomputable section
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Atlas X} {x : X} {z : E} {U V : Opens X}


theorem represent (A : Atlas X) (x : X) (b : LocalRing A.object x) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : A.Ring U), germAt A.object hx s = b :=
  A.object.space.presheaf.exists_germ_eq b

theorem represent_both (A : Atlas X) (x : X) (b c : LocalRing A.object x) :
    ∃ (U : Opens X) (hx : x ∈ U) (s t : A.Ring U),
      germAt A.object hx s = b ∧ germAt A.object hx t = c := by
  obtain ⟨V,hv,v,rfl⟩ := represent A x b
  obtain ⟨W,hw,w,rfl⟩ := represent A x c
  exact ⟨V ⊓ W,⟨hv,hw⟩,_,_,germAt_res (R := A.object)
    (inf_le_left : V ⊓ W ≤ V) _ v,germAt_res (R := A.object) (inf_le_right : V ⊓ W ≤ W) _ w⟩

theorem represent_good {f : X → ℂ} (hf : A.Good f x) :
    ∃ (U : Opens X) (_ : x ∈ U) (s : A.Ring U), Atlas.extend s =ᶠ[𝓝 x] f := by
  obtain ⟨D,hs,ho,hd⟩ := mem_nhds_iff.mp hf.near
  let B : Opens X := ⟨D,ho⟩
  let s := A.ofGood B f (fun _ hy => hs hy)
  refine ⟨B,hd,s,?_⟩
  filter_upwards [ho.eventually_mem hd] with y hy
  exact Atlas.extend_eq s ⟨y,hy⟩

structure Param (A : Atlas X) (x : X) (z : E) where
  into : E → X
  out : X → E
  forward : Tendsto into (𝓝 z) (𝓝 x)
  back : Tendsto out (𝓝 x) (𝓝 z)
  left : ∀ᶠ u in 𝓝 z, out (into u) = u
  right : ∀ᶠ y in 𝓝 x, into (out y) = y
  pull : ∀ f : X → ℂ, A.Good f x → AnalyticAt ℂ (f ∘ into) z
  push : ∀ f : E → ℂ, AnalyticAt ℂ f z → A.Good (f ∘ out) x

namespace Param
variable (P : Param A x z)

def read (b : LocalRing A.object x) : holRing z :=
  let h := represent A x b
  germ (P.pull _ (Atlas.extend_good h.choose_spec.choose_spec.choose h.choose_spec.choose))

theorem read_germ (hu : x ∈ U) (s : A.Ring U) :
    P.read (germAt A.object hu s) = germ (P.pull _ (Atlas.extend_good s hu)) := by
  let h := represent A x (germAt A.object hu s)
  apply (germ_eq (hf := P.pull _ (Atlas.extend_good h.choose_spec.choose_spec.choose
    h.choose_spec.choose))).mpr
  exact ((germ_equal h.choose_spec.choose hu h.choose_spec.choose_spec.choose s).mp
    h.choose_spec.choose_spec.choose_spec).comp_tendsto P.forward

theorem read_bijective : Function.Bijective P.read := by
  constructor
  · intro a b he
    obtain ⟨U,hu,s,t,rfl,rfl⟩ := represent_both A x a b
    rw [P.read_germ,P.read_germ] at he
    apply (germ_equal hu hu s t).mpr
    filter_upwards [P.back.eventually (germ_eq.mp he),P.right] with y hy hr
    simpa only [Function.comp_apply,hr] using hy
  · intro a
    obtain ⟨f,hf,rfl⟩ := germ_repr a
    obtain ⟨U,hu,s,hs⟩ := represent_good (P.push f hf)
    refine ⟨germAt A.object hu s,?_⟩
    rw [P.read_germ]
    apply germ_eq.mpr
    filter_upwards [P.forward.eventually hs,P.left] with q hq h
    exact hq.trans (congrArg f h)

theorem read_add (a b : LocalRing A.object x) :
    P.read (a + b) = P.read a + P.read b := by
  obtain ⟨U,hu,s,t,rfl,rfl⟩ := represent_both A x a b
  rw [← map_add,P.read_germ,P.read_germ,P.read_germ]
  apply (germ_eq (hg := (P.pull _ (Atlas.extend_good s hu)).add
    (P.pull _ (Atlas.extend_good t hu)))).mpr
  filter_upwards [P.forward.eventually (U.isOpen.eventually_mem hu)] with q hq
  let y : U := ⟨P.into q,hq⟩
  change Atlas.extend (s + t) y = Atlas.extend s y + Atlas.extend t y
  rw [Atlas.extend_eq,Atlas.extend_eq,Atlas.extend_eq,← Atlas.value,← Atlas.value,← Atlas.value,map_add]

theorem read_mul (a b : LocalRing A.object x) :
    P.read (a * b) = P.read a * P.read b := by
  obtain ⟨U,hu,s,t,rfl,rfl⟩ := represent_both A x a b
  rw [← map_mul,P.read_germ,P.read_germ,P.read_germ]
  apply (germ_eq (hg := (P.pull _ (Atlas.extend_good s hu)).mul
    (P.pull _ (Atlas.extend_good t hu)))).mpr
  filter_upwards [P.forward.eventually (U.isOpen.eventually_mem hu)] with q hq
  let y : U := ⟨P.into q,hq⟩
  change Atlas.extend (s * t) y = Atlas.extend s y * Atlas.extend t y
  rw [Atlas.extend_eq,Atlas.extend_eq,Atlas.extend_eq,← Atlas.value,← Atlas.value,← Atlas.value,map_mul]

def equiv : LocalRing A.object x ≃+* holRing z where
  toEquiv := Equiv.ofBijective P.read P.read_bijective
  map_add' := P.read_add
  map_mul' := P.read_mul

theorem equiv_germ (hu : x ∈ U) (s : A.Ring U) :
    P.equiv (germAt A.object hu s) = germ (P.pull _ (Atlas.extend_good s hu)) :=
  P.read_germ hu s

end Param

end
end KT3.Jet
#print axioms KT3.Jet.represent
#print axioms KT3.Jet.represent_both
#print axioms KT3.Jet.represent_good
#print axioms KT3.Jet.Param.read_germ
#print axioms KT3.Jet.Param.read_bijective
#print axioms KT3.Jet.Param.read_add
#print axioms KT3.Jet.Param.read_mul
#print axioms KT3.Jet.Param.equiv_germ
