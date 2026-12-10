module

public import PrimeCirculants.Main
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-! Vertex-transitive graphs of prime order admit cyclic coordinates. -/
namespace PrimeCirculants
open SimpleGraph Finset
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The permutations preserving and reflecting adjacency. -/
private def autos (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {f | ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {_ _} hf hg x y => (hf _ _).trans (hg x y)
  inv_mem' := by
    intro f hf x y
    change G.Adj (f.symm x) (f.symm y) ↔ G.Adj x y
    simpa using (hf (f.symm x) (f.symm y)).symm

/-- Orbit-stabilizer and Cauchy give a full cycle of automorphisms. -/
theorem cyclic_coordinates [Fintype V] [Fact (Fintype.card V).Prime]
    (ht : ∀ x y, ∃ e : G ≃g G, e x = y) :
    ∃ e : ZMod (Fintype.card V) ≃ V, Circulant (G.comap e) := by
  classical
  have hp := (Fact.out : (Fintype.card V).Prime)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp.pos
  let A := autos G
  have ho : MulAction.orbit A x = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨e,rfl⟩ := ht x y
    exact MulAction.mem_orbit_iff.mpr ⟨⟨e.toEquiv,fun _ _ => e.map_adj_iff⟩,rfl⟩
  have hd : Fintype.card V ∣ Fintype.card A := by
    have hc := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A x
    have he : Fintype.card (MulAction.orbit A x) = Fintype.card V := by
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun y => by rw [ho]; exact Set.mem_univ y))
    rw [he] at hc
    exact ⟨_,hc.symm⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card _ hd
  let σ : Equiv.Perm V := a.val
  have hσ : orderOf σ = Fintype.card V := (Subgroup.orderOf_coe a).trans ha
  have hc := Equiv.Perm.isCycle_of_prime_order'' hp hσ
  have hs : σ.support = univ := eq_univ_of_card _ (hc.orderOf.symm.trans hσ)
  have moved (y : V) : σ y ≠ y := Equiv.Perm.mem_support.mp (by rw [hs]; exact mem_univ _)
  let f (i : ZMod (Fintype.card V)) := (σ ^ i.val) x
  have reduce (n : ℕ) : σ ^ (n % Fintype.card V) = σ ^ n := by
    rw [← hσ, pow_mod_orderOf]
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨n,_,_,hn⟩ := (hc.sameCycle (moved x) (moved y)).exists_pow_eq σ
    exact ⟨n,by simpa only [f,ZMod.val_natCast,reduce] using hn⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,ZMod.card _⟩)
  refine ⟨e,?_⟩
  intro i j
  change G.Adj (f i) (f j) ↔ G.Adj (f 0) (f (j-i))
  have h0 : f 0 = x := by simp [f]
  have hj : f j = (σ ^ i.val) (f (j-i)) := by
    have add (k) : f (i+k) = (σ ^ i.val) (f k) := by
      simp only [f,ZMod.val_add,reduce,pow_add,Equiv.Perm.mul_apply]
    simpa using add (j-i)
  rw [hj,h0]
  have pres : ∀ u v, G.Adj ((σ ^ i.val) u) ((σ ^ i.val) v) ↔ G.Adj u v :=
    A.pow_mem a.property i.val
  exact pres x _

private lemma indep_le [Finite W] (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  obtain ⟨s,hs⟩ := exists_isNIndepSet_indepNum (G := G)
  have hi : H.IsIndepSet (↑(s.map e.toEquiv.toEmbedding) : Set W) := by
    rw [isIndepSet_iff]
    intro x hx y hy ne adj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact hs.isIndepSet ha hb (fun h => ne (congrArg e h)) (e.map_adj_iff.mp adj)
  simpa only [card_map,hs.card_eq] using hi.card_le_indepNum

/-- Relabel each branch, preserving the actual induced connectivity and contacts. -/
def ShallowModel.transport {n : ℕ} (M : ShallowModel G n) (e : G ≃g H) :
    ShallowModel H n where
  branch i := (M.branch i).map e.toEquiv.toEmbedding
  small i := by rw [card_map]; exact M.small i
  connected i := by
    have bij : Set.BijOn e (M.branch i : Set V)
        (↑((M.branch i).map e.toEquiv.toEmbedding) : Set W) := by
      refine ⟨fun a ha => (mem_map' _).mpr ha,e.injective.injOn,?_⟩
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
      exact ⟨a,ha,rfl⟩
    exact (e.induce bij).connected_iff.mp (M.connected i)
  disjoint i j ne := (disjoint_map _).mpr (M.disjoint i j ne)
  touch i j ne := by
    obtain ⟨a,ha,b,hb,adj⟩ := M.touch i j ne
    exact ⟨_,(mem_map' _).mpr ha,_,(mem_map' _).mpr hb,e.map_adj_iff.mpr adj⟩

/-- Prime-order vertex-transitive graphs with no independent triple. -/
theorem prime_transitive_hadwiger [Fintype V] (hp : (Fintype.card V).Prime)
    (ht : ∀ x y, ∃ e : G ≃g G, e x = y) (al : G.indepNum ≤ 2) :
    ∃ n : ℕ, G.chromaticNumber = ↑n ∧ Nonempty (ShallowModel G n) := by
  let _ : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨e,c⟩ := cyclic_coordinates ht
  let iso := Iso.comap e G
  obtain ⟨n,chi,⟨M⟩⟩ := hadwiger c ((indep_le iso).trans al)
  exact ⟨n,(chromaticNumber_congr iso).symm.trans chi,⟨M.transport iso⟩⟩

/-- The spanning conclusion in the original labelling, including the exact colour count. -/
theorem prime_transitive_tiling [Fintype V] (hp : (Fintype.card V).Prime)
    (ht : ∀ x y, ∃ e : G ≃g G, e x = y) (al : G.indepNum ≤ 2)
    (nc : G ≠ ⊤) (odd : Fintype.card V % 2 = 1) :
    G.chromaticNumber = ↑(Fintype.card V/2 + 1 : ℕ) ∧
    ∃ M : ShallowModel G (Fintype.card V/2 + 1), (M.branch 0).card = 1 ∧
      (∀ i : Fin (Fintype.card V/2), (M.branch i.succ).card = 2) ∧
      ∀ v : V, ∃ i, v ∈ M.branch i := by
  let _ : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨e,c⟩ := cyclic_coordinates ht
  let iso := Iso.comap e G
  have ne : G.comap e ≠ ⊤ := by
    intro h
    apply nc
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [← iso.symm.map_adj_iff]
    change (G.comap e).Adj (e.symm x) (e.symm y) ↔ (⊤ : SimpleGraph V).Adj x y
    rw [h, top_adj, top_adj]
    exact e.symm.injective.ne_iff
  obtain ⟨chi,M,one,two,cover⟩ := odd_case c ((indep_le iso).trans al) ne odd
  refine ⟨(chromaticNumber_congr iso).symm.trans chi,M.transport iso,?_,?_,?_⟩
  · simp only [ShallowModel.transport,card_map,one,card_singleton]
  · intro i
    simp only [ShallowModel.transport,card_map,two]
  · intro v
    obtain ⟨w,rfl⟩ := iso.surjective v
    have hw : w ∈ univ.biUnion M.branch := by rw [cover]; exact mem_univ _
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact ⟨i,(mem_map' iso.toEquiv.toEmbedding).mpr hi⟩

end PrimeCirculants
