/-
  The number of global roundings of a graph is at most n + 1.
  Conjectures 1.2 and 2.4 of T. Asano, N. Katoh, H. Tamaki, T. Tokuyama,
  "The structure and number of global roundings of a graph" (COCOON 2003, Theoret. Comput. Sci. 2004).

  READ ONLY TWO PARTS.
  1. INPUT:  the definitions directly below, up to `def Statement`.
  2. OUTPUT: the final theorems at the end of the file, and the line that Lean prints:
       'asano_katoh_tamaki_tokuyama' depends on axioms: [propext, Classical.choice, Quot.sound]
     These are standard axioms of Lean. The word `sorryAx` would mean "not proved".

  Check:  lean Proof.lean      (core Lean 4 only, no Mathlib; a few seconds)
-/

/-- A weighted graph with the vertices `0, …, n-1`. The weights of the edges are positive. -/
structure Graph (n : Nat) where
  adj    : Fin n → Fin n → Prop
  symm   : ∀ u v, adj u v → adj v u
  w      : Fin n → Fin n → Nat
  w_symm : ∀ u v, w u v = w v u
  w_pos  : ∀ u v, adj u v → 0 < w u v

/-- `G.Walk u v p`: the list `p` of vertices is a walk in the graph from `u` to `v`. -/
inductive Graph.Walk {n : Nat} (G : Graph n) : Fin n → Fin n → List (Fin n) → Prop
  | single (u) : G.Walk u u [u]
  | step (u x v p) : G.adj u x → G.Walk x v p → G.Walk u v (u :: p)

/-- The weight of a list of vertices: the sum of the weights of its edges. -/
def Graph.weight {n : Nat} (G : Graph n) : List (Fin n) → Nat
  | a :: b :: p => G.w a b + G.weight (b :: p)
  | _ => 0

/-- `p` is a shortest path from `u` to `v`. (The weights are positive, so a shortest walk never
visits a vertex two times: see `shortest_nodup`.) All shortest paths count, also when there are many. -/
def Graph.Shortest {n : Nat} (G : Graph n) (u v : Fin n) (p : List (Fin n)) : Prop :=
  G.Walk u v p ∧ ∀ q, G.Walk u v q → G.weight p ≤ G.weight q

/-- The sum of the values of `b` on the vertices of the path `p`. -/
def total {n : Nat} (b : Fin n → Int) : List (Fin n) → Int
  | [] => 0
  | v :: p => b v + total b p

/-- A compatible set of `m` different 0-1 vectors `B 0, …, B (m-1)`: on each shortest path, the sums
of two vectors differ by at most 1. (The global roundings of one real input vector are such a set,
and each such set is the set of global roundings of its mean value: Lemmas 2.2 and 2.3 of the paper.) -/
structure Compatible {n : Nat} (G : Graph n) (m : Nat) (B : Fin m → Fin n → Int) : Prop where
  binary   : ∀ i v, B i v = 0 ∨ B i v = 1
  distinct : ∀ i j, (∀ v, B i v = B j v) → i = j
  close    : ∀ i j u v p, G.Shortest u v p → total (B i) p ≤ total (B j) p + 1

/-- The sum `f 0 + … + f (m-1)`. -/
def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m+1, f => f 0 + sumFin m (fun i => f i.succ)

/-- For each connected weighted graph `G` with `n` vertices:
1. a compatible set has at most `n + 1` vectors,
2. a compatible set with `n + 1` vectors exists,
3. each compatible set is affinely independent: it is the set of corners of a simplex. -/
def Statement : Prop :=
  ∀ (n : Nat) (G : Graph n), (∀ u v, ∃ p, G.Walk u v p) →
    (∀ m B, Compatible G m B → m ≤ n + 1) ∧
    (∃ B, Compatible G (n + 1) B) ∧
    (∀ m B, Compatible G m B → ∀ c : Fin m → Int,
      sumFin m c = 0 → (∀ v, sumFin m (fun i => c i * B i v) = 0) → ∀ i, c i = 0)

/-! ## The proof (no need to read it: Lean checks it) -/

section Sums

theorem sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) : sumFin m f = sumFin m g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_add : ∀ {m : Nat} (f g : Fin m → Int), sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g
  | 0, _, _ => rfl
  | m+1, f, g => by simp only [sumFin]; rw [sumFin_add (fun i => f i.succ)]; omega

theorem sumFin_smul : ∀ {m : Nat} (k : Int) (f : Fin m → Int), sumFin m (fun i => k * f i) = k * sumFin m f
  | 0, _, _ => by simp [sumFin]
  | m+1, k, f => by simp only [sumFin]; rw [sumFin_smul k (fun i => f i.succ), Int.mul_add]

theorem sumFin_zero : ∀ {m : Nat}, sumFin m (fun _ => 0) = 0
  | 0 => rfl
  | m+1 => by simp only [sumFin]; rw [sumFin_zero]; rfl

theorem sumFin_single : ∀ {m : Nat} (f : Fin m → Int) (i : Fin m), (∀ j, j ≠ i → f j = 0) → sumFin m f = f i
  | m+1, f, i, h => by
    simp only [sumFin]
    refine Fin.cases ?_ (fun k => ?_) i (motive := fun i => (∀ j, j ≠ i → f j = 0) → f 0 + sumFin m (fun i => f i.succ) = f i) h
    · intro h
      rw [sumFin_congr (g := fun _ => 0) (fun j => h j.succ (Fin.succ_ne_zero j)), sumFin_zero, Int.add_zero]
    · intro h
      rw [h 0 (Ne.symm (Fin.succ_ne_zero k)), Int.zero_add]
      exact sumFin_single (fun i => f i.succ) k (fun j hj => h j.succ (fun e => hj (Fin.succ_inj.mp e)))

/-- `n` homogeneous linear equations in `m > n` unknowns have a nonzero integer solution -/
theorem dependent : ∀ (n m : Nat), n < m → ∀ A : Fin n → Fin m → Int,
    ∃ c : Fin m → Int, (∃ i, c i ≠ 0) ∧ ∀ r, sumFin m (fun i => c i * A r i) = 0
  | 0, m, h, _ => ⟨fun _ => 1, ⟨⟨0, h⟩, by simp⟩, fun r => r.elim0⟩
  | n+1, 0, h, _ => absurd h (by omega)
  | n+1, m+1, h, A => by
    by_cases hz : ∀ r, A r 0 = 0
    · refine ⟨fun i => if i = 0 then 1 else 0, ⟨0, by simp⟩, fun r => ?_⟩
      rw [sumFin_single _ 0 (fun j hj => by simp [hj])]; simp [hz r]
    · have ⟨p, hp⟩ : ∃ r, A r 0 ≠ 0 := Classical.byContradiction (fun hn => hz (fun r => Classical.byContradiction (fun h => hn ⟨r, h⟩)))
      -- eliminate the unknown 0 with row p
      let others : Fin n → Fin (n+1) := fun r => if r.castSucc < p then r.castSucc else r.succ
      have cover : ∀ r, r ≠ p → ∃ q, others q = r := by
        intro r hr
        by_cases hlt : r < p
        · refine ⟨⟨r.val, by omega⟩, ?_⟩
          simp only [others]; rw [if_pos (by simpa [Fin.lt_def] using hlt)]; rfl
        · have h1 : p.val < r.val := by
            have : r.val ≠ p.val := fun e => hr (Fin.ext e)
            have : ¬ r.val < p.val := hlt
            omega
          refine ⟨⟨r.val-1, by omega⟩, ?_⟩
          simp only [others]; rw [if_neg (by simp [Fin.lt_def]; omega)]
          apply Fin.ext; simp; omega
      obtain ⟨c, ⟨i, hi⟩, hc⟩ := dependent n m (by omega) (fun q i => A p 0 * A (others q) i.succ - A (others q) 0 * A p i.succ)
      let s := sumFin m (fun i => c i * A p i.succ)
      refine ⟨Fin.cases (-s) (fun i => A p 0 * c i), ⟨i.succ, ?_⟩, fun r => ?_⟩
      · simp only [Fin.cases_succ]; exact Int.mul_ne_zero hp hi
      · have split : sumFin (m+1) (fun i => (Fin.cases (-s) (fun i => A p 0 * c i) i : Int) * A r i)
            = -s * A r 0 + A p 0 * sumFin m (fun i => c i * A r i.succ) := by
          simp only [sumFin, Fin.cases_zero, Fin.cases_succ]
          rw [← sumFin_smul]; congr 1; exact sumFin_congr (fun i => by rw [Int.mul_assoc])
        rw [split]
        by_cases hr : r = p
        · subst hr; show -s * A r 0 + A r 0 * s = 0; grind
        · obtain ⟨q, hq⟩ := cover r hr
          have h1 := hc q
          rw [hq] at h1
          have e : sumFin m (fun i => c i * (A p 0 * A r i.succ - A r 0 * A p i.succ))
              = A p 0 * sumFin m (fun i => c i * A r i.succ) + (- A r 0) * s := by
            rw [← sumFin_smul, ← sumFin_smul, ← sumFin_add]
            exact sumFin_congr (fun i => by grind)
          rw [e] at h1; grind

end Sums

section Algebra
variable {n m : Nat} (B : Fin m → Fin n → Int)

/-- the functions on the index set that are linear combinations of `1` and of the coordinates -/
inductive Span : (Fin m → Int) → Prop
  | one : Span (fun _ => 1)
  | var (v) : Span (fun i => B i v)
  | add (f g) : Span f → Span g → Span (fun i => f i + g i)
  | smul (k : Int) (f) : Span f → Span (fun i => k * f i)

theorem Span.of_eq {f g : Fin m → Int} (h : Span B f) (e : ∀ i, g i = f i) : Span B g := by
  have : g = f := funext e
  rw [this]; exact h

theorem Span.const (k : Int) : Span B (fun _ => k) :=
  (Span.smul k _ Span.one).of_eq B (fun _ => by simp)

theorem Span.total (p : List (Fin n)) : Span B (fun i => total (B i) p) := by
  induction p with
  | nil => exact Span.const B 0
  | cons v p ih => exact Span.add _ _ (Span.var v) ih

/-- if a product of each two coordinates is in the span, then the span is closed under products -/
theorem Span.mul (h : ∀ u v, Span B (fun i => B i u * B i v)) {f g : Fin m → Int} (hf : Span B f) (hg : Span B g) :
    Span B (fun i => f i * g i) := by
  have h1 : ∀ {f}, Span B f → ∀ v, Span B (fun i => f i * B i v) := by
    intro f hf v
    induction hf with
    | one => exact (Span.var v).of_eq B (fun i => by simp)
    | var u => exact h u v
    | add f g _ _ ihf ihg => exact (Span.add _ _ ihf ihg).of_eq B (fun i => by grind)
    | smul k f _ ih => exact (Span.smul k _ ih).of_eq B (fun i => by grind)
  induction hg with
  | one => exact hf.of_eq B (fun i => by simp)
  | var v => exact h1 hf v
  | add a b _ _ iha ihb => exact (Span.add _ _ iha ihb).of_eq B (fun i => by grind)
  | smul k a _ ih => exact (Span.smul k _ ih).of_eq B (fun i => by grind)

/-- a relation between the vectors kills the whole span -/
theorem Span.kill {c : Fin m → Int} (h0 : sumFin m c = 0) (h1 : ∀ v, sumFin m (fun i => c i * B i v) = 0)
    {f : Fin m → Int} (hf : Span B f) : sumFin m (fun i => c i * f i) = 0 := by
  induction hf with
  | one => rw [sumFin_congr (g := c) (fun i => by simp)]; exact h0
  | var v => exact h1 v
  | add f g _ _ ihf ihg => rw [sumFin_congr (g := fun i => c i * f i + c i * g i) (fun i => by grind), sumFin_add, ihf, ihg]; rfl
  | smul k f _ ih => rw [sumFin_congr (g := fun i => k * (c i * f i)) (fun i => by grind), sumFin_smul, ih]; simp

/-- products of coordinates in the span, and different vectors: each relation is trivial -/
theorem independent (bin : ∀ i v, B i v = 0 ∨ B i v = 1) (dist : ∀ i j, (∀ v, B i v = B j v) → i = j)
    (h : ∀ u v, Span B (fun i => B i u * B i v)) {c : Fin m → Int} (h0 : sumFin m c = 0)
    (h1 : ∀ v, sumFin m (fun i => c i * B i v) = 0) (j : Fin m) : c j = 0 := by
  -- the function that is 1 at j and 0 at each vector different from j on the list l
  have sep : ∀ l : List (Fin n), ∃ f, Span B f ∧ f j = 1 ∧ ∀ i v, v ∈ l → B i v ≠ B j v → f i = 0 := by
    intro l
    induction l with
    | nil => exact ⟨_, Span.one, rfl, fun i v hv => by simp at hv⟩
    | cons a l ih =>
      obtain ⟨f, hf, f1, f2⟩ := ih
      have hg : ∃ g, Span B g ∧ g j = 1 ∧ ∀ i, B i a ≠ B j a → g i = 0 := by
        rcases bin j a with h | h
        · refine ⟨fun i => 1 + (-1) * B i a, Span.add _ _ Span.one (Span.smul _ _ (Span.var a)), by simp [h], fun i hi => ?_⟩
          rcases bin i a with h' | h'
          · exact absurd (h'.trans h.symm) hi
          · simp [h']
        · refine ⟨_, Span.var a, h, fun i hi => ?_⟩
          rcases bin i a with h' | h'
          · exact h'
          · exact absurd (h'.trans h.symm) hi
      obtain ⟨g, hg, g1, g2⟩ := hg
      refine ⟨_, Span.mul B h hf hg, by simp [f1, g1], fun i v hv hne => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · simp [g2 i hne]
      · simp [f2 i v hv hne]
  obtain ⟨f, hf, f1, f2⟩ := sep (List.finRange n)
  have := Span.kill B h0 h1 hf
  rw [sumFin_single _ j (fun i hi => ?_)] at this
  · simpa [f1] using this
  · have : ∃ v, B i v ≠ B j v := Classical.byContradiction (fun hn =>
      hi (dist i j (fun v => Classical.byContradiction (fun h => hn ⟨v, h⟩))))
    obtain ⟨v, hv⟩ := this
    simp [f2 i v (List.mem_finRange v) hv]

end Algebra

section TwoValues
variable {n m : Nat} {B : Fin m → Fin n → Int}

/-- integers with pairwise differences at most 1 are in `{s, s+1}` -/
theorem two_values (f : Fin m → Int) (h : ∀ i j, f i ≤ f j + 1) : ∃ s, ∀ i, f i = s ∨ f i = s + 1 := by
  by_cases hm : ∃ i j, f i = f j + 1
  · obtain ⟨i, j, e⟩ := hm
    exact ⟨f j, fun k => by have := h k j; have := h i k; omega⟩
  · by_cases h0 : ∃ i : Fin m, True
    · obtain ⟨i, _⟩ := h0
      refine ⟨f i, fun k => Or.inl ?_⟩
      have h1 := h k i; have h2 := h i k
      have h3 : f k ≠ f i + 1 := fun e => hm ⟨k, i, e⟩
      have h4 : f i ≠ f k + 1 := fun e => hm ⟨i, k, e⟩
      omega
    · exact ⟨0, fun k => absurd ⟨k, trivial⟩ h0⟩

/-- KEY STEP: if `f`, `g` and `f + g` have two consecutive values, then `f * g` is in the span of `1, f, g` -/
theorem mul_span {f g : Fin m → Int} (hf : Span B f) (hg : Span B g) (cf : ∀ i j, f i ≤ f j + 1)
    (cg : ∀ i j, g i ≤ g j + 1) (cs : ∀ i j, f i + g i ≤ f j + g j + 1) : Span B (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := two_values f cf
  obtain ⟨t, ht⟩ := two_values g cg
  obtain ⟨r, hr⟩ := two_values (fun i => f i + g i) cs
  have comb : ∀ a b k : Int, Span B (fun i => a * f i + b * g i + k) := fun a b k =>
    Span.add _ _ (Span.add _ _ (Span.smul _ _ hf) (Span.smul _ _ hg)) (Span.const B k)
  by_cases h : r ≤ s + t
  · refine (comb t s (-(s*t))).of_eq B (fun i => ?_)
    rcases hs i with h1 | h1 <;> rcases ht i with h2 | h2 <;> have h3 := hr i <;> simp only at h3 <;> rw [h1, h2] at h3 ⊢
    · grind
    · grind
    · grind
    · omega
  · refine (comb (t+1) (s+1) (-((s+1)*(t+1)))).of_eq B (fun i => ?_)
    rcases hs i with h1 | h1 <;> rcases ht i with h2 | h2 <;> have h3 := hr i <;> simp only at h3 <;> rw [h1, h2] at h3 ⊢
    · omega
    · grind
    · grind
    · grind

end TwoValues

section Paths
variable {n : Nat} {G : Graph n}

theorem total_append (b : Fin n → Int) (p q : List (Fin n)) : total b (p ++ q) = total b p + total b q := by
  induction p with
  | nil => simp [total]
  | cons v p ih => simp only [List.cons_append, total, ih]; omega

theorem Graph.Walk.ne_nil {u v p} (h : G.Walk u v p) : ∃ q, p = u :: q := by cases h <;> exact ⟨_, rfl⟩

/-- a walk, read from the end -/
theorem Graph.Walk.snoc {u x v p} (h : G.Walk u x p) (a : G.adj x v) :
    G.Walk u v (p ++ [v]) ∧ G.weight (p ++ [v]) = G.weight p + G.w x v := by
  induction h with
  | single u => exact ⟨.step _ _ _ _ a (.single _), by simp [Graph.weight]⟩
  | step u y x p e h ih =>
    obtain ⟨q, rfl⟩ := h.ne_nil
    have ih := ih a
    refine ⟨.step _ _ _ _ e ih.1, ?_⟩
    have := ih.2
    simp only [List.cons_append, Graph.weight] at this ⊢; omega

theorem Graph.Walk.unsnoc {u v p} (h : G.Walk u v p) : p = [v] ∧ u = v ∨
    ∃ x q, p = q ++ [v] ∧ G.Walk u x q ∧ G.adj x v ∧ G.weight p = G.weight q + G.w x v := by
  induction h with
  | single u => exact Or.inl ⟨rfl, rfl⟩
  | step u y v p e h ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨x, q, rfl, h1, h2, h3⟩
    · exact ⟨u, [u], rfl, .single _, e, by simp [Graph.weight]⟩
    · obtain ⟨r, rfl⟩ := h1.ne_nil
      refine ⟨x, u :: (y :: r), rfl, .step _ _ _ _ e h1, h2, ?_⟩
      simp only [List.cons_append, Graph.weight] at h3 ⊢; omega

/-- remove the first vertex of a shortest path -/
theorem Graph.Shortest.tail {u v p} (h : G.Shortest u v p) : p = [v] ∧ u = v ∨
    ∃ x q, p = u :: q ∧ G.Shortest x v q := by
  obtain ⟨hw, hm⟩ := h
  cases hw with
  | single => exact Or.inl ⟨rfl, rfl⟩
  | step _ x _ q e hq =>
    right
    refine ⟨x, q, rfl, hq, fun r hr => ?_⟩
    have := hm (u :: r) (.step _ _ _ _ e hr)
    obtain ⟨q', rfl⟩ := hq.ne_nil; obtain ⟨r', rfl⟩ := hr.ne_nil
    simp only [Graph.weight] at this; omega

/-- remove the last vertex of a shortest path -/
theorem Graph.Shortest.init {u v p} (h : G.Shortest u v p) : p = [v] ∧ u = v ∨
    ∃ x q, p = q ++ [v] ∧ G.Shortest u x q := by
  obtain ⟨hw, hm⟩ := h
  rcases hw.unsnoc with h | ⟨x, q, rfl, hq, e, hwt⟩
  · exact Or.inl h
  · right
    refine ⟨x, q, rfl, hq, fun r hr => ?_⟩
    have h1 := hm _ (hr.snoc e).1
    have h2 := (hr.snoc e).2
    omega

theorem shortest_single (u : Fin n) : G.Shortest u u [u] :=
  ⟨.single u, fun _ _ => Nat.zero_le _⟩

theorem shortest_exists {u v : Fin n} (h : ∃ p, G.Walk u v p) : ∃ p, G.Shortest u v p := by
  have : ∀ k, (∃ p, G.Walk u v p ∧ G.weight p ≤ k) → ∃ p, G.Shortest u v p := by
    intro k
    induction k with
    | zero => rintro ⟨p, h, e⟩; exact ⟨p, h, fun q _ => by omega⟩
    | succ k ih =>
      rintro ⟨p, h, e⟩
      by_cases hq : ∃ q, G.Walk u v q ∧ G.weight q ≤ k
      · exact ih hq
      · refine ⟨p, h, fun q hq' => ?_⟩
        have : ¬ G.weight q ≤ k := fun h => hq ⟨q, hq', h⟩
        omega
  obtain ⟨p, hp⟩ := h
  exact this _ ⟨p, hp, Nat.le_refl _⟩

/-- the part of a walk from a vertex `x` on the walk -/
theorem Graph.Walk.from_mem {u v p} (h : G.Walk u v p) {x} (hx : x ∈ p) :
    ∃ q, G.Walk x v q ∧ G.weight q ≤ G.weight p := by
  induction h with
  | single u => rw [List.mem_singleton.mp hx]; exact ⟨_, .single _, Nat.le_refl _⟩
  | step u y v p e h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .step _ _ _ _ e h, Nat.le_refl _⟩
    · obtain ⟨q, h1, h2⟩ := ih hx
      obtain ⟨r, rfl⟩ := h.ne_nil
      exact ⟨q, h1, by simp only [Graph.weight]; omega⟩

/-- a shortest path has no repeated vertex -/
theorem shortest_nodup {u v : Fin n} {p} (h : G.Shortest u v p) : p.Nodup := by
  have hw := h.1
  induction hw with
  | single u => simp
  | step u y v p e hp ih =>
    rcases h.tail with ⟨h1, _⟩ | ⟨x, q, h1, h2⟩
    · simp only [List.cons.injEq] at h1; rw [h1.2] at hp; exact absurd hp (fun h => by cases h)
    · simp only [List.cons.injEq, true_and] at h1; subst h1
      have hs : G.Shortest y v p := ⟨hp, fun r hr => by
        have := h.2 (u :: r) (.step _ _ _ _ e hr)
        obtain ⟨q', rfl⟩ := hp.ne_nil; obtain ⟨r', rfl⟩ := hr.ne_nil
        simp only [Graph.weight] at this; omega⟩
      refine List.nodup_cons.mpr ⟨fun hu => ?_, ih hs⟩
      obtain ⟨q, h3, h4⟩ := hp.from_mem hu
      have h5 := h.2 q h3
      obtain ⟨q', rfl⟩ := hp.ne_nil
      have := G.w_pos u y e
      simp only [Graph.weight] at h5; omega

end Paths

/-- the product of two coordinates is in the span -/
theorem pair_span {n m : Nat} {G : Graph n} {B : Fin m → Fin n → Int} (hB : Compatible G m B)
    (hG : ∀ u v, ∃ p, G.Walk u v p) (u v : Fin n) : Span B (fun i => B i u * B i v) := by
  obtain ⟨p, hp⟩ := shortest_exists (hG u v)
  have cl : ∀ {x y q}, G.Shortest x y q → ∀ i j, total (B i) q ≤ total (B j) q + 1 := fun h i j => hB.close i j _ _ _ h
  have one : ∀ (x : Fin n) i j, B i x ≤ B j x + 1 := fun x i j => by
    have := cl (shortest_single x) i j; simpa [total] using this
  have sq : Span B (fun i => B i v * B i v) := (Span.var v).of_eq B (fun i => by
    rcases hB.binary i v with h | h <;> simp [h])
  rcases hp.init with ⟨_, rfl⟩ | ⟨x, q, rfl, hq⟩
  · exact sq
  · -- the path is q followed by v, and q starts with u
    have A : Span B (fun i => total (B i) q * B i v) :=
      mul_span (Span.total B q) (Span.var v) (cl hq) (one v) (fun i j => by
        have := cl hp i j; simpa [total_append, total] using this)
    rcases hq.tail with ⟨rfl, rfl⟩ | ⟨y, r, rfl, hr⟩
    · exact A.of_eq B (fun i => by simp [total])
    · -- q is u followed by r, and r followed by v is also a shortest path
      rcases hp.tail with ⟨h, _⟩ | ⟨z, r', h, hrv⟩
      · simp at h
      · simp only [List.cons_append, List.cons.injEq, true_and] at h; subst h
        have C : Span B (fun i => total (B i) r * B i v) :=
          mul_span (Span.total B r) (Span.var v) (cl hr) (one v) (fun i j => by
            have := cl hrv i j; simpa [total_append, total] using this)
        exact (Span.add _ _ A (Span.smul (-1) _ C)).of_eq B (fun i => by simp only [total]; grind)

/-- the zero vector and the unit vectors -/
def units (n : Nat) : Fin (n+1) → Fin n → Int := fun i v => if i.val = v.val + 1 then 1 else 0

theorem units_total {n : Nat} (i : Fin (n+1)) (p : List (Fin n)) (hp : p.Nodup) : 0 ≤ total (units n i) p ∧ total (units n i) p ≤ 1 ∧
    ((∀ v ∈ p, i.val ≠ v.val + 1) → total (units n i) p = 0) := by
  induction p with
  | nil => simp [total]
  | cons a p ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.mp hp
    have ⟨i1, i2, i3⟩ := ih h2
    simp only [total]
    by_cases h : i.val = a.val + 1
    · have : total (units n i) p = 0 := i3 (fun v hv e => h1 (by
        have : v = a := Fin.ext (by omega)
        rwa [this] at hv))
      rw [this]; simp only [units, h, if_true]
      exact ⟨by omega, by omega, fun hh => absurd rfl (hh a (List.mem_cons_self))⟩
    · have : units n i a = 0 := by simp [units, h]
      rw [this]
      exact ⟨by omega, by omega, fun hh => by rw [i3 (fun v hv => hh v (List.mem_cons_of_mem _ hv))]; rfl⟩

/-! ## Final theorems -/

/-- **The conjectures of Asano, Katoh, Tamaki and Tokuyama are true.** -/
theorem asano_katoh_tamaki_tokuyama : Statement := by
  intro n G hG
  have ind : ∀ m B, Compatible G m B → ∀ c : Fin m → Int,
      sumFin m c = 0 → (∀ v, sumFin m (fun i => c i * B i v) = 0) → ∀ i, c i = 0 :=
    fun m B hB c h0 h1 i => independent B hB.binary hB.distinct (pair_span hB hG) h0 h1 i
  refine ⟨fun m B hB => ?_, ⟨units n, ?_, ?_, ?_⟩, ind⟩
  · refine Nat.le_of_not_lt (fun hlt => ?_)
    obtain ⟨c, ⟨i, hi⟩, hc⟩ := dependent (n+1) m hlt (Fin.cases (fun _ => 1) (fun v i => B i v))
    refine hi (ind m B hB c ?_ (fun v => ?_) i)
    · have := hc 0; simpa using this
    · have := hc v.succ; simpa using this
  · intro i v; unfold units; split <;> simp
  · intro i j h
    apply Fin.ext
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · rcases Nat.eq_zero_or_pos j.val with hj | hj
      · omega
      · have := h ⟨j.val-1, by omega⟩
        simp only [units] at this
        rw [if_neg (by omega), if_pos (by omega)] at this; exact absurd this (by decide)
    · have := h ⟨i.val-1, by omega⟩
      simp only [units] at this
      rw [if_pos (by omega)] at this
      by_cases e : j.val = i.val - 1 + 1
      · omega
      · rw [if_neg e] at this; exact absurd this (by decide)
  · intro i j u v p hp
    have h1 := units_total i p (shortest_nodup hp)
    have h2 := units_total j p (shortest_nodup hp)
    omega

#print axioms asano_katoh_tamaki_tokuyama
