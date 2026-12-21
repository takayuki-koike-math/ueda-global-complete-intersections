import JetOrder
import JetDivisionGerm
import Mathlib.RingTheory.Ideal.Operations

/-! # Germs and the transverse coordinate ideal -/
open Filter Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace KT3.Jet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {x : E} {d : ℕ}


def holRing (x : E) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {a | ∃ f : E → ℂ, AnalyticAt ℂ f x ∧ (f : Germ (𝓝 x) ℂ) = a}
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩

def germ {f : E → ℂ} (hf : AnalyticAt ℂ f x) : holRing x :=
  ⟨f,f,hf,rfl⟩

theorem germ_eq {f g : E → ℂ} {hf : AnalyticAt ℂ f x} {hg : AnalyticAt ℂ g x} :
    germ hf = germ hg ↔ f =ᶠ[𝓝 x] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem germ_repr (a : holRing x) : ∃ (f : E → ℂ) (hf : AnalyticAt ℂ f x), germ hf = a := by
  obtain ⟨f,hf,e⟩ := a.property
  exact ⟨f,hf,Subtype.ext e⟩

abbrev NormalRing (x : E) (ι : Type) [Fintype ι] :=
  holRing (x,(0 : ι → ℂ))

theorem coordinate_regular (x : E) (i : ι) :
    AnalyticAt ℂ (fun q : E × (ι → ℂ) => q.2 i) (x,0) :=
  (analyticAt_pi_iff (f := fun j (q : E × (ι → ℂ)) => q.2 j)).mp analyticAt_snd i

def normalIdeal (x : E) (ι : Type) [Fintype ι] : Ideal (NormalRing x ι) :=
  Ideal.span (Set.range fun i : ι => germ (coordinate_regular x i))

def level (x : E) (ι : Type) [Fintype ι] (d : ℕ) : Ideal (NormalRing x ι) where
  carrier := {a | ∃ (f : E × (ι → ℂ) → ℂ) (hf : AnalyticAt ℂ f (x,0)),
    germ hf = a ∧ f =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d)}
  zero_mem' := by
    refine ⟨fun _ => 0,analyticAt_const,rfl,IsBigO.of_bound 0 ?_⟩
    simp
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl,h⟩ ⟨g,hg,rfl,k⟩
    exact ⟨_,hf.add hg,rfl,h.add k⟩
  smul_mem' := by
    rintro a _ ⟨g,hg,rfl,k⟩
    obtain ⟨f,hf,rfl⟩ := germ_repr a
    refine ⟨_,hf.mul hg,rfl,?_⟩
    exact ((hf.continuousAt.tendsto.isBigO_one ℝ).mul k).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ => one_mul _)

theorem level_iff {f : E × (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f (x,0)) :
    germ hf ∈ level x ι d ↔ f =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d) := by
  constructor
  · rintro ⟨_,_,he,h⟩
    exact h.congr' (germ_eq.mp he) EventuallyEq.rfl
  · exact fun h => ⟨f,hf,rfl,h⟩

theorem ideal_le_level (x : E) (ι : Type) [Fintype ι] (d : ℕ) :
    normalIdeal x ι ^ d ≤ level x ι d := by
  have h1 : normalIdeal x ι ≤ level x ι 1 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (level_iff (coordinate_regular x i)).mpr
    refine IsBigO.of_bound 1 ?_
    filter_upwards with q
    rw [pow_one,norm_norm,one_mul]
    exact norm_le_pi_norm q.2 i
  induction d with
  | zero =>
    intro a _
    obtain ⟨f,hf,rfl⟩ := germ_repr a
    apply (level_iff hf).mpr
    simpa only [pow_zero] using hf.continuousAt.tendsto.isBigO_one ℝ
  | succ d ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨f,hf,rfl⟩ := germ_repr a
    obtain ⟨g,hg,rfl⟩ := germ_repr b
    have h := ((level_iff hf).mp (ih ha)).mul ((level_iff hg).mp (h1 hb))
    apply (level_iff (d := d+1) (hf.mul hg)).mpr
    exact h.congr' EventuallyEq.rfl (Eventually.of_forall fun q => by dsimp only; rw [pow_one,pow_succ])

end KT3.Jet
end
#print axioms KT3.Jet.germ_eq
#print axioms KT3.Jet.germ_repr
#print axioms KT3.Jet.level_iff
#print axioms KT3.Jet.ideal_le_level
