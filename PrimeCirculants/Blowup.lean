module

public import PrimeCirculants.Transitive

@[expose] public section

namespace PrimeCirculants
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {n m k : ℕ}

/-- Replace each vertex by an `m`-clique and each edge by a complete bipartite graph. -/
def cliqueBlowup (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∨ x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => h.elim (fun e => .inl e.symm) (fun e => .inr ⟨e.1.symm, e.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.2 rfl)⟩

/-- Copy each base branch into each of the `m` layers. Copies of the same branch
touch inside the clique over any vertex of that branch. -/
def ShallowModel.cliqueBlowup (M : ShallowModel G n) (le : k ≤ n * m) :
    ShallowModel (PrimeCirculants.cliqueBlowup G m) k := by
  let f (i : Fin k) : Fin n × Fin m := finProdFinEquiv.symm (i.castLE le)
  have inj : Function.Injective f := finProdFinEquiv.symm.injective.comp (Fin.castLE_injective le)
  let emb (a : Fin m) := Function.Embedding.sectL V a
  let B (i : Fin k) := (M.branch (f i).1).map (emb (f i).2)
  refine ⟨B, fun i => (card_map _).le.trans (M.small _), ?_, ?_, ?_⟩
  · intro i
    let g : G.induce (M.branch (f i).1 : Set V) →g
        (PrimeCirculants.cliqueBlowup G m).induce (B i : Set _) :=
      ⟨fun x => ⟨_, (mem_map' (emb (f i).2)).mpr x.property⟩, fun e => Or.inl e⟩
    apply (M.connected _).map g
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,eq⟩ := mem_map.mp hj
    have hxy : y = x := congrArg Prod.fst eq
    have lay : (f i).2 = (f j).2 := (congrArg Prod.snd eq).symm
    apply (Finset.disjoint_left.mp (M.disjoint _ _ (fun h => ne (inj (Prod.ext h lay))))) hx
    exact hxy ▸ hy
  · intro i j ne
    by_cases same : (f i).1 = (f j).1
    · obtain ⟨⟨x,hx⟩⟩ := (M.connected (f i).1).nonempty
      exact ⟨_,(mem_map' _).mpr hx,_,(mem_map' _).mpr (same ▸ hx),
        Or.inr ⟨rfl,fun h => ne (inj (Prod.ext same h))⟩⟩
    · obtain ⟨x,hx,y,hy,edge⟩ := M.touch _ _ same
      exact ⟨_,(mem_map' _).mpr hx,_,(mem_map' _).mpr hy,Or.inl edge⟩

/-- A coloring with `n` colors gives a coloring with `n * m` colors on the blowup. -/
theorem colorable_cliqueBlowup (c : G.Colorable n) (m : ℕ) :
    (cliqueBlowup G m).Colorable (n * m) := by
  obtain ⟨C⟩ := c
  refine ⟨Coloring.mk (fun x => finProdFinEquiv (C x.1, x.2)) ?_⟩
  intro x y adj eq
  have pair := finProdFinEquiv.injective eq
  exact adj.elim (fun e => (C.valid e) (congrArg Prod.fst pair))
    (fun e => e.2 (congrArg (Prod.snd : Fin n × Fin m → Fin m) pair))

/-- Uniform clique blowups of any prime-order vertex-transitive base with independence
number at most two satisfy Hadwiger with at most two vertices per branch. -/
theorem prime_transitive_cliqueBlowup [Fintype V] (hp : (Fintype.card V).Prime)
    (ht : ∀ x y, ∃ e : G ≃g G, e x = y) (al : G.indepNum ≤ 2) (m : ℕ) :
    ∃ k : ℕ, (cliqueBlowup G m).chromaticNumber = ↑k ∧
      Nonempty (ShallowModel (cliqueBlowup G m) k) := by
  obtain ⟨n,chi,⟨M⟩⟩ := prime_transitive_hadwiger hp ht al
  have c : G.Colorable n := chromaticNumber_le_iff_colorable.mp chi.le
  have bound := (colorable_cliqueBlowup c m).chromaticNumber_le
  exact ⟨_,(ENat.natCast_toNat (bound.trans_lt (ENat.natCast_lt_top _)).ne).symm,
    ⟨M.cliqueBlowup (ENat.toNat_le_of_le_natCast bound)⟩⟩

/-- Projection is injective on independent sets and its image remains independent. -/
private theorem indepNum_cliqueBlowup_le [Fintype V] (m : ℕ) :
    (cliqueBlowup G m).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨s,hs⟩ := exists_isNIndepSet_indepNum (G := cliqueBlowup G m)
  have inj : Set.InjOn Prod.fst (s : Set (V × Fin m)) := by
    intro x hx y hy eq
    by_contra ne
    exact hs.isIndepSet hx hy ne (Or.inr ⟨eq,fun h => ne (Prod.ext eq h)⟩)
  have hi : G.IsIndepSet (↑(s.image Prod.fst) : Set V) := by
    intro a ha b hb ne adj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact hs.isIndepSet hx hy (fun h => ne (congrArg Prod.fst h)) (Or.inl adj)
  simpa only [card_image_of_injOn inj, hs.card_eq] using hi.card_le_indepNum

private theorem card_le_twice_colors [Fintype V] (al : G.indepNum ≤ 2) (c : G.Colorable n) :
    Fintype.card V ≤ n * 2 := by
  classical
  obtain ⟨C⟩ := c
  have bound (i : Fin n) : (univ.filter fun x => C x = i).card ≤ 2 := by
    apply le_trans _ al
    apply IsIndepSet.card_le_indepNum
    simpa [Coloring.colorClass, Set.ext_iff] using C.isIndepSet_colorClass i
  have cover := card_eq_sum_card_fiberwise
    (show Set.MapsTo C (↑(univ : Finset V)) (↑(univ : Finset (Fin n))) by simp)
  simpa using cover.trans_le (sum_le_sum (fun i _ => bound i))

/-- Traverse one complement Hamilton cycle in each layer and color pairs of consecutive
vertices together, including the pairs that cross a layer boundary. -/
private theorem colorable_cycle_cliqueBlowup {p : ℕ} [Fact p.Prime]
    (e : ZMod p ≃ V) (c : Circulant (G.comap e)) (nc : G ≠ ⊤) (m : ℕ) :
    (cliqueBlowup G m).Colorable ((m*p+1)/2) := by
  have missing : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    exact nc (top_unique fun x y a => h x y a.ne)
  obtain ⟨x,y,ne,hole⟩ := missing
  let d := e.symm y - e.symm x
  have nd : d ≠ 0 := sub_ne_zero.mpr (e.symm.injective.ne ne.symm)
  have hd : ¬ (G.comap e).Adj 0 d := fun h => hole (by simpa using (c _ _).mpr h)
  let coord (v : V) := e.symm v / d
  let index (x : V × Fin m) : Fin (m*p) :=
    finProdFinEquiv (x.2, ⟨(coord x.1).val, ZMod.val_lt _⟩)
  have restore (x : V × Fin m) : ((index x).val : ZMod p) * d = e.symm x.1 := by
    change (((coord x.1).val + p*x.2.val : ℕ) : ZMod p) * d = _
    simp [coord,nd]
  have inj : Function.Injective index := by
    intro a b eq
    apply Prod.ext
    · apply e.symm.injective
      rw [← restore a, ← restore b, eq]
    · exact congrArg Prod.fst (finProdFinEquiv.injective eq)
  have consecutive {a b : V × Fin m} (h : (index b).val = (index a).val + 1) :
      ¬ (cliqueBlowup G m).Adj a b := by
    have step : e.symm b.1 = e.symm a.1 + d := by
      rw [← restore a, ← restore b, h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have diff : e.symm b.1 - e.symm a.1 = d := by rw [step, add_sub_cancel_left]
    rintro (adj|⟨same,_⟩)
    · apply hd
      rw [← diff]
      exact (c _ _).mp (by simpa using adj)
    · exact nd (by rw [← diff, same, sub_self])
  let color (x : V × Fin m) : Fin ((m*p+1)/2) := ⟨(index x).val/2, by
    have := (index x).isLt
    omega⟩
  refine ⟨Coloring.mk color ?_⟩
  intro a b adj eq
  have same : (index a).val / 2 = (index b).val / 2 := congrArg Fin.val eq
  have ne' : (index a).val ≠ (index b).val := fun h => adj.ne (inj (Fin.ext h))
  rcases (show (index b).val = (index a).val+1 ∨ (index a).val = (index b).val+1 by omega)
      with h|h
  · exact consecutive h adj
  · exact consecutive h adj.symm

/-- For a noncomplete base of odd prime order, the minor in the uniform clique blowup
has at least `m / 2` branches more than its exact chromatic number. -/
theorem prime_transitive_cliqueBlowup_quantitative [Fintype V] (hp : (Fintype.card V).Prime)
    (ht : ∀ x y, ∃ e : G ≃g G, e x = y) (al : G.indepNum ≤ 2) (nc : G ≠ ⊤)
    (odd : Fintype.card V % 2 = 1) (m : ℕ) :
    (cliqueBlowup G m).chromaticNumber = ↑((m*Fintype.card V+1)/2 : ℕ) ∧
      Nonempty (ShallowModel (cliqueBlowup G m) ((Fintype.card V/2+1)*m)) := by
  let _ : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨e,c⟩ := cyclic_coordinates ht
  have upper := (colorable_cycle_cliqueBlowup e c nc m).chromaticNumber_le
  have finite := (upper.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨_,M,_⟩ := prime_transitive_tiling hp ht al nc odd
  refine ⟨le_antisymm upper ?_, ⟨M.cliqueBlowup le_rfl⟩⟩
  have lower := card_le_twice_colors ((indepNum_cliqueBlowup_le m).trans al)
    (colorable_chromaticNumber_of_fintype (cliqueBlowup G m))
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card V)] at lower
  conv_rhs => rw [← ENat.natCast_toNat finite]
  exact_mod_cast (show (m*Fintype.card V+1)/2 ≤ (cliqueBlowup G m).chromaticNumber.toNat by omega)

end PrimeCirculants
