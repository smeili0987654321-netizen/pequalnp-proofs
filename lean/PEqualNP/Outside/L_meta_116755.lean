import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116755

open PEqualNP.CircuitLowerBounds

def edgeList : List ℕ := [0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edgeList.length / 2,
    (List.ofFn x).getD (edgeList.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edgeList.getD (2 * i + 1) 0) false = true)

def fastTarget (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) ||
  (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)

theorem ofFn_getD (x : Fin 8 → Bool) (u : Fin 8) :
    (List.ofFn x).getD u.val false = x u := by
  cases u with
  | mk val isLt =>
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact isLt)]
    exact List.getElem_ofFn _

theorem edge_at (x : Fin 8 → Bool) (i : ℕ) (u v : Fin 8)
    (heu : edgeList.getD (2 * i) 0 = u.val) (hev : edgeList.getD (2 * i + 1) 0 = v.val) :
    ((List.ofFn x).getD (edgeList.getD (2 * i) 0) false = true ∧
     (List.ofFn x).getD (edgeList.getD (2 * i + 1) 0) false = true) ↔
    (x u = true ∧ x v = true) := by
  rw [heu, hev, ofFn_getD x u, ofFn_getD x v]

theorem target_eq_fast (x : Fin 8 → Bool) : target x = fastTarget x := by
  apply Bool.eq_iff_iff.mpr
  unfold target fastTarget
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi9 : i < 9 := hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · obtain ⟨h1, h2⟩ := (edge_at x 0 0 6 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 1 1 6 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 2 2 6 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 3 3 6 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 4 0 7 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 5 1 7 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 6 2 7 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 7 4 7 rfl rfl).mp h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (edge_at x 8 5 7 rfl rfl).mp h; simp [h1, h2]
    · omega
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, by decide, (edge_at x 0 0 6 rfl rfl).mpr h⟩
    · exact ⟨1, by decide, (edge_at x 1 1 6 rfl rfl).mpr h⟩
    · exact ⟨2, by decide, (edge_at x 2 2 6 rfl rfl).mpr h⟩
    · exact ⟨3, by decide, (edge_at x 3 3 6 rfl rfl).mpr h⟩
    · exact ⟨4, by decide, (edge_at x 4 0 7 rfl rfl).mpr h⟩
    · exact ⟨5, by decide, (edge_at x 5 1 7 rfl rfl).mpr h⟩
    · exact ⟨6, by decide, (edge_at x 6 2 7 rfl rfl).mpr h⟩
    · exact ⟨7, by decide, (edge_at x 7 4 7 rfl rfl).mpr h⟩
    · exact ⟨8, by decide, (edge_at x 8 5 7 rfl rfl).mpr h⟩

def witnessGates : List Gate :=
  [⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [4, 9]⟩,
   ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [13, 14]⟩]

theorem witness_ok : ∀ g ∈ witnessGates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ofFn_eight (x : Fin 8 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [List.ofFn_succ]

theorem witness_bool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    Circuit.eval ⟨witnessGates, 15⟩ [b0, b1, b2, b3, b4, b5, b6, b7] =
    ((b0 && b6) || (b1 && b6) || (b2 && b6) || (b3 && b6) ||
     (b0 && b7) || (b1 && b7) || (b2 && b7) || (b4 && b7) || (b5 && b7)) := by
  intro b0 b1 b2 b3 b4 b5 b6 b7
  simp only [Circuit.eval, Circuit.wires, witnessGates, GateOp.eval, List.foldl, List.map,
    List.all, List.any, id_eq, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, Bool.or_false, Bool.and_true]
  cases b6 <;> cases b7 <;> simp [Bool.or_comm, Bool.or_left_comm]

theorem witness_eval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨witnessGates, 15⟩ (List.ofFn x) = target x := by
  intro x
  rw [ofFn_eight x, witness_bool (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7), target_eq_fast x]
  rfl

def partner (p : Fin 8) : Fin 8 :=
  match p.val with
  | 0 => 6 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 7 | 5 => 7 | 6 => 3 | _ => 4

def witX (p : Fin 8) : Fin 8 → Bool := fun i => decide (i = partner p)

theorem dep_fast : ∀ p : Fin 8,
    fastTarget (Function.update (witX p) p true) ≠ fastTarget (Function.update (witX p) p false) := by
  decide

theorem dep_all (p : Fin 8) :
    target (Function.update (witX p) p true) ≠ target (Function.update (witX p) p false) := by
  rw [target_eq_fast, target_eq_fast]
  exact dep_fast p

def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

theorem isNot_iff (op : GateOp) : isNot op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNot]

def effInputs (g : Gate) : List ℕ :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

theorem eff_eval (g : Gate) (w : List Bool) :
    g.op.eval ((effInputs g).map fun i => w.getD i false) =
    g.op.eval (g.inputs.map fun i => w.getD i false) := by
  cases g with
  | mk op ins =>
    cases op <;> simp [effInputs]
    cases ins <;> simp [GateOp.eval]

def stepCone (m : ℕ) (g : Gate) (S : Finset ℕ) : Finset ℕ :=
  if m ∈ S then S.erase m ∪ (effInputs g).toFinset else S

def backCone : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _, [], S => S
  | m, g :: gs, S => stepCone m g (backCone (m + 1) gs S)

theorem getD_snoc_eq {w : List Bool} {b : Bool} {m : ℕ} (hm : w.length = m) :
    (w ++ [b]).getD m false = b := by
  subst hm; simp

theorem getD_snoc_ne {w : List Bool} {b : Bool} {k m : ℕ} (hm : w.length = m) (hne : k ≠ m) :
    (w ++ [b]).getD k false = w.getD k false := by
  subst hm
  by_cases hk : k < w.length
  · exact List.getD_append w [b] false k hk
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem backCone_sound : ∀ (gs : List Gate) (m : ℕ) (S : Finset ℕ) (w w' : List Bool),
    w.length = m → w'.length = m →
    (∀ k ∈ backCone m gs S, w.getD k false = w'.getD k false) →
    ∀ k ∈ S, (Circuit.wires ⟨gs, 0⟩ w).getD k false = (Circuit.wires ⟨gs, 0⟩ w').getD k false
  | [], _, S, w, w', _, _, h, k, hk => h k hk
  | g :: gs, m, S, w, w', hw, hw', h, k, hk => by
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    let v' := g.op.eval (g.inputs.map fun i => w'.getD i false)
    apply backCone_sound gs (m + 1) S (w ++ [v]) (w' ++ [v']) (by simp [hw]) (by simp [hw']) _ k hk
    intro j hj
    by_cases hm : m ∈ backCone (m + 1) gs S
    · have hv : v = v' := by
        dsimp only [v, v']
        rw [← eff_eval g w, ← eff_eval g w']
        congr 1
        apply List.map_congr_left
        intro i hi
        exact h i (by simp [backCone, stepCone, hm, hi])
      by_cases hjm : j = m
      · subst hjm
        rw [getD_snoc_eq hw, getD_snoc_eq hw', hv]
      · rw [getD_snoc_ne hw hjm, getD_snoc_ne hw' hjm]
        exact h j (by simp [backCone, stepCone, hm, hj, hjm])
    · have hjm : j ≠ m := fun e => hm (e ▸ hj)
      rw [getD_snoc_ne hw hjm, getD_snoc_ne hw' hjm]
      exact h j (by simp [backCone, stepCone, hm, hj])

def binCount : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNot g.op then 0 else 1) + binCount gs

def notCount : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNot g.op then 1 else 0) + notCount gs

theorem count_sum : ∀ gs : List Gate, binCount gs + notCount gs = gs.length
  | [] => rfl
  | g :: gs => by
    have ih := count_sum gs
    simp only [binCount, notCount, List.length_cons]
    cases isNot g.op <;> simp <;> omega

theorem notCount_pos : ∀ {gs : List Gate}, (∃ g ∈ gs, g.op = GateOp.not) → 1 ≤ notCount gs
  | [], ⟨_, h, _⟩ => nomatch h
  | g :: gs, ⟨g', hg', hnot⟩ => by
    simp only [notCount]
    rcases List.mem_cons.mp hg' with rfl | hmem
    · rw [(isNot_iff _).mpr hnot]; simp
    · have ih := notCount_pos ⟨g', hmem, hnot⟩
      cases isNot g.op
      · simpa using ih
      · simp

theorem eff_len_bound (g : Gate) (hlen : g.inputs.length ≤ 2) :
    (effInputs g).length ≤ if isNot g.op then 1 else 2 := by
  cases hop : g.op <;> simp [effInputs, isNot, hop] <;> omega

theorem stepCone_card (m : ℕ) (g : Gate) (S : Finset ℕ) (hlen : g.inputs.length ≤ 2) :
    (stepCone m g S).card ≤ S.card + (if isNot g.op then 0 else 1) := by
  unfold stepCone
  by_cases hm : m ∈ S
  · simp only [hm, ↓reduceIte]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨m, hm⟩
    have her : (S.erase m).card = S.card - 1 := Finset.card_erase_of_mem hm
    have hun : (S.erase m ∪ (effInputs g).toFinset).card ≤ (S.erase m).card + (effInputs g).toFinset.card :=
      Finset.card_union_le _ _
    have htf : (effInputs g).toFinset.card ≤ (effInputs g).length := List.toFinset_card_le _
    have hel := eff_len_bound g hlen
    cases h : isNot g.op <;> simp [h] at hel ⊢ <;> omega
  · simp only [hm, ↓reduceIte]
    cases isNot g.op <;> simp

theorem backCone_card : ∀ (gs : List Gate) (m : ℕ) (S : Finset ℕ),
    (∀ g ∈ gs, g.inputs.length ≤ 2) → (backCone m gs S).card ≤ S.card + binCount gs
  | [], _, S, _ => by simp [backCone, binCount]
  | g :: gs, m, S, hlen => by
    simp only [backCone, binCount]
    have h1 := stepCone_card m g (backCone (m + 1) gs S) (hlen g List.mem_cons_self)
    have h2 := backCone_card gs (m + 1) S (fun g' hg' => hlen g' (List.mem_cons_of_mem _ hg'))
    omega

theorem eight_le_of_has_not (gates : List Gate) (o : ℕ)
    (hlen : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (heval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = target x) :
    8 ≤ gates.length := by
  by_contra hlt
  have hnp := notCount_pos hnot
  have hcs := count_sum gates
  let S := backCone 8 gates {o}
  have hbc : S.card ≤ 7 := by
    have hc := backCone_card gates 8 {o} hlen
    simp only [Finset.card_singleton] at hc
    change S.card ≤ 1 + binCount gates at hc
    omega
  let hit : Finset (Fin 8) := Finset.univ.filter (fun p : Fin 8 => p.val ∈ S)
  have himg : hit.image Fin.val ⊆ S := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_filter.mp hp).2
  have hinj : Set.InjOn (Fin.val : Fin 8 → ℕ) hit := fun a _ b _ h => Fin.ext h
  have hhit_le : hit.card ≤ 7 := by
    have h1 : hit.card = (hit.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
    have h2 : (hit.image Fin.val).card ≤ S.card := Finset.card_le_card himg
    omega
  have huniv : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
  have hne_univ : hit ≠ Finset.univ := fun heq => by rw [heq, huniv] at hhit_le; omega
  have hex : ∃ p : Fin 8, p.val ∉ S := by
    by_contra hnone
    apply hne_univ
    ext p
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_contra hp
    exact hnone ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hex
  let x := Function.update (witX p) p true
  let y := Function.update (witX p) p false
  have hagree : ∀ k ∈ S, (List.ofFn x).getD k false = (List.ofFn y).getD k false := by
    intro k hk
    by_cases hk8 : k < 8
    · have hkp : (⟨k, hk8⟩ : Fin 8) ≠ p := fun e => hp (by rw [← e]; exact hk)
      change (List.ofFn x).getD (⟨k, hk8⟩ : Fin 8).val false =
             (List.ofFn y).getD (⟨k, hk8⟩ : Fin 8).val false
      rw [ofFn_getD x ⟨k, hk8⟩, ofFn_getD y ⟨k, hk8⟩]
      dsimp only [x, y]
      rw [Function.update_of_ne hkp, Function.update_of_ne hkp]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  have hsame : Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Circuit.eval ⟨gates, o⟩ (List.ofFn y) := by
    show (Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD o false =
         (Circuit.wires ⟨gates, 0⟩ (List.ofFn y)).getD o false
    exact backCone_sound gates 8 {o} (List.ofFn x) (List.ofFn y) (by simp) (by simp) hagree o
      (Finset.mem_singleton_self o)
  rw [heval x, heval y] at hsame
  exact dep_all p hsame

end PEqualNP.Outside.L_meta_116755

theorem PEqualNP.Outside.L_meta_116755 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hfit _ heval
  by_cases hnot : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · have h8 : 8 ≤ gates.length :=
      PEqualNP.Outside.L_meta_116755.eight_le_of_has_not gates o (fun g hg => (hfit g hg).2) hnot heval
    refine ⟨PEqualNP.Outside.L_meta_116755.witnessGates, 15, PEqualNP.Outside.L_meta_116755.witness_ok, ?_, PEqualNP.Outside.L_meta_116755.witness_eval⟩
    show 8 ≤ gates.length
    exact h8
  · refine ⟨gates, o, ?_, le_rfl, heval⟩
    intro g hg
    rcases (hfit g hg).1 with ha | ho | hn
    · exact ⟨Or.inl ha, (hfit g hg).2⟩
    · exact ⟨Or.inr ho, (hfit g hg).2⟩
    · exact False.elim (hnot ⟨g, hg, hn⟩)
