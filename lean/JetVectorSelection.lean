import JetVectorForward
import JetVectorContact

/-! # Diagonal selection from unrelated finite systems in any codimension -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {B : Coordinates N ι} {u v a b : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y}


abbrev Coefficients (U : J → Opens Y) (ι : Type) [Fintype ι] := Family U (Entries ι)

def blocks (F : Coefficients U ι) (j : J) (p : Y) : Blocks ι := fun d => value F d j p

def truncated (F : Coefficients U ι) (m : ℕ) : System J ι Y :=
  fun j p => part (blocks F j p) m

def Holomorphic (A : Atlas Y) (F : Coefficients U ι) :=
  ∀ j p, p ∈ U j → ∀ d, ∀ a, A.Good (fun y => blocks F j y d a) p

structure Formal (A : Atlas Y) (B : Coordinates N ι) (F : Coefficients U ι) : Prop where
  hol : Holomorphic A F
  stage : ∀ m, ∃ u, OfType A B m u ∧ Inverse A U (truncated F m) u

omit [Nonempty ι] in
theorem Inverse.swap (h : Inverse A U u v) (hu : ∀ j, Tangent A (U j) (u j)) :
    Inverse A U v u := fun j =>
  ⟨hu j,fun p hp => ((h j).2 p hp).mono fun _ he => he.symm⟩

omit [Nonempty ι] in
theorem trunc_tangent {F : Coefficients U ι} (h : Holomorphic A F) (m : ℕ) (j : J) :
    Tangent A (U j) (truncated F m j) := part_tangent m (h j)

variable [CompactSpace Y] [ConnectedSpace Y]
open KT3.FlatPicard

variable (cov : iSup U = ⊤) (cl : Cech.Closed N)
    (nt : ∀ d : ℕ, 0 < d → Cech.classOf cov (negative N d) (negative_closed cl d) ≠ 0)

include cov cl nt in
theorem same_order (hu : OfType A B m u) (hv : OfType A B m v) (hj : p ∈ U j) :
    Close (u j p) (v j p) m :=
  coeff_close (hu.tangent j) (hv.tangent j) hj
    fun d hd => coefficients_equal cov cl nt hu hv d hd j p hj

include cov cl nt in
theorem inverse_coeff (hu : OfType A B m u) (hv : OfType A B m v)
    (ha : Inverse A U u a) (hb : Inverse A U v b) (hj : p ∈ U j) :
    ∀ d, d < m → coeffAt (a j) p d = coeffAt (b j) p d :=
  close_coeff (ha j).1 (hb j).1 hj
    (inverse_contact hu.tangent hv.tangent ha hb hj (same_order cov cl nt hu hv hj))

include cov cl nt in
theorem select_coefficients (h : Infinite A B) :
    ∃ F : Coefficients U ι, Holomorphic A F ∧
      ∀ m u a, OfType A B m u → Inverse A U u a →
        ∀ j p, p ∈ U j → ∀ d, d < m → blocks F j p d = coeffAt (a j) p d := by
  choose v hv using h
  choose b hb using fun m => inverse_system (hv m).tangent
  let F : Coefficients U ι := fun d s => coeffAt (b (d+1) s.1) s.2.val d
  have e (j : J) (p : Y) (hj : p ∈ U j) (d : ℕ) :
      blocks F j p d = coeffAt (b (d+1) j) p d := by
    rw [blocks,JetEquations.value,dite_eq_left hj]
  refine ⟨F,?_,?_⟩
  · intro j p hj d a
    apply (coeff_good (hb (d+1) j).1 hj d a).congr
    exact ((U j).isOpen.eventually_mem hj).mono fun y hy => congrFun (e j y hy d).symm a
  · intro m u a hu ha j p hj d hd
    exact (e j p hj d).trans (inverse_coeff cov cl nt (hv (d+1)) (hu.lower hd)
      (hb (d+1)) ha hj d (Nat.lt_succ_self d))

include cov cl nt in
theorem formal_exists (h : Infinite A B) : ∃ F, Formal A B F := by
  obtain ⟨F,hf,key⟩ := select_coefficients cov cl nt h
  refine ⟨F,hf,?_⟩
  intro m
  obtain ⟨u,hu⟩ := h m
  obtain ⟨a,ha⟩ := inverse_system hu.tangent
  obtain ⟨v,hv⟩ := inverse_system (trunc_tangent hf m)
  have ht := fun j => (hv j).1
  refine ⟨v,hu.transfer ht ?_,hv⟩
  intro j p hj
  refine close_near (hu.tangent j) (ht j) (fun y hy => ?_) hj
  refine inverse_contact (fun k => (ha k).1) (trunc_tangent hf m)
    (ha.swap hu.tangent) hv hy ?_
  unfold truncated
  rw [part_congr (key m u a hu ha j y hy)]
  exact coeff_fixed (ha j).1 hy m

include cov cl nt in
theorem formal_unique {F G : Coefficients U ι} (hf : Formal A B F) (hg : Formal A B G) :
    F = G := by
  funext d s
  rcases s with ⟨j,p,hj⟩
  have hb (r : ℕ) (_ : r ≤ d+1) :
      Close (part (blocks F j p) r) (part (blocks G j p) r) r := by
    obtain ⟨u,hu,ha⟩ := hf.stage r
    obtain ⟨v,hv,he⟩ := hg.stage r
    have heq := inverse_contact (u := u) (v := v) (a := truncated F r) (b := truncated G r)
      (j := j) (p := p) (m := r) hu.tangent hv.tangent (ha.swap (trunc_tangent hf.hol r))
      (he.swap (trunc_tangent hg.hol r)) hj (same_order cov cl nt hu hv hj)
    unfold truncated at heq
    exact heq
  have e := part_unique hb d (Nat.lt_succ_self d)
  rwa [blocks,blocks,JetEquations.value,JetEquations.value,dite_eq_left hj,dite_eq_left hj] at e

end
end KT3.VectorJet
#print axioms KT3.VectorJet.same_order
#print axioms KT3.VectorJet.inverse_coeff
#print axioms KT3.VectorJet.select_coefficients
#print axioms KT3.VectorJet.formal_exists
#print axioms KT3.VectorJet.formal_unique
