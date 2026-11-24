import AlejandroPlayground.Printing
import AlejandroPlayground.Semantics
import Mathlib.Algebra.Field.ZMod

/-Bounds rules-/

def ruleBinary {pc : pConfig} (g c : Clause pc) : Bool :=
  match g,c with
  | .cstr (.eqz (.add (.mul (.var x) (.var y)) (.neg (.var z)))),
    .cstr (.range (.var t) l u) => x = y && y = z && z = t && l = 0 && u = 1
  | _,_ => false

theorem ruleBinarySound {pc : pConfig} (ρ : Nat → ZMod pc.p) (g c : Clause pc)
  (h : ruleBinary g c = true) : g.holds ρ → c.holds ρ := by
  intro h'
  simp only [ruleBinary] at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ ⟨ ⟨ ⟨ h1, h2 ⟩ , h3 ⟩ , h4 ⟩ , h5 ⟩
    simp only [Clause.holds, Cstr.holds, Expr.eval, Expr.evalInt] at h' ⊢
    rw [h1, h3, h2, h3] at h'
    rename_i t l u
    have hf : ρ t * (ρ t - 1) = 0 := by
      rw [mul_sub, mul_one, sub_eq_add_neg]
      exact h'
    rw[h4, h5]
    have hm0 : 0 < pc.midpoint := by
      rw [pc.midpoint_ok]
      omega
    have hp : 2 ≤ pc.p := pc.p_prime.two_le
    have hm1 : 1 < pc.midpoint := by
      rw [pc.midpoint_ok]
      omega
    rcases mul_eq_zero.mp hf with h0 | h1
    · simp [toSigned, h0, hm0]
    · have h : ρ t = 1 := sub_eq_zero.mp h1
      have hv : (1 : ZMod pc.p).val = 1 := ZMod.val_one'' (by omega)
      simp [toSigned, h, hv, hm1]
  · contradiction

def ruleConstant {pc : pConfig} (g c : Clause pc) : Bool :=
  match g, c with
  | .cstr (.eqz (.add (.var x) (.neg (.const v)))),
    .cstr (.range (.var t) l u) =>
      x = t && l = toSigned v && u = toSigned v
  | _, _ => false

theorem ruleConstantSound {pc : pConfig} (ρ : Nat → ZMod pc.p)
    (g c : Clause pc) (h : ruleConstant g c = true) :
    g.holds ρ → c.holds ρ := by
  intro h'
  simp only [ruleConstant] at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ ⟨ h1, h2 ⟩ , h3 ⟩
    simp only [Clause.holds, Cstr.holds, Expr.eval, Expr.evalInt] at h' ⊢
    rw [h1, add_neg_eq_zero] at h'
    rw [h2, h3, h']
    simp
  · contradiction

def ruleMergeRoots {pc : pConfig} (g1 g2 c : Clause pc) : Bool :=
  match g1, g2, c with
  | .cstr (.range (.var x) a1 a2),
    .cstr (.range (.var y) b1 b2),
    .cstr (.range (.var t) l u) =>
      x = y && y = t && l = max a1 b1 && u = min a2 b2
  | _, _, _ => false

theorem ruleMergeRootsSound {pc : pConfig} (ρ : Nat → ZMod pc.p)
  (g1 g2 c : Clause pc)
  (h1 : g1.holds ρ) (h2 : g2.holds ρ)
  (h : ruleMergeRoots g1 g2 c = true) : c.holds ρ := by
  simp only [ruleMergeRoots] at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ ⟨ ⟨ h3, h4 ⟩ , h5 ⟩ , h6 ⟩
    simp only [Clause.holds, Cstr.holds, Expr.evalInt] at h1 h2 ⊢
    rw[h3] at h1
    rw[h4] at h1 h2
    rw[h5, h6]
    rcases h1 with ⟨ h11, h12 ⟩
    rcases h2 with ⟨ h21, h22 ⟩
    constructor
    · exact max_le h11 h21
    · exact le_min h12 h22
  · contradiction

def sameVar {pc : pConfig} (e : Expr pc) : Option Nat :=
  match e with
  | .var x => some x
  | .const _ => none
  | .add e1 e2 =>
    match sameVar e1, sameVar e2 with
    | some x, some y => if x = y then some x else none
    | _, _ => none
  | .neg e' => sameVar e'
  | .mul e1 e2 =>
    match sameVar e1, sameVar e2 with
    | some x, some y => if x = y then some x else none
    | _, _ => none

def isExpRec {pc : pConfig} (x : Nat) : Expr pc → Option Nat
  | .var y => if decide (y = x) then some 1 else none
  | .const _ => none
  | .add _ _ => none
  | .neg _ => none --Es necesario
  | .mul e1 e2 => match isExpRec x e1, isExpRec x e2 with
    | some n1, some n2 => some (n1 + n2)
    | _ , _ => none

def ruleExp {pc : pConfig} (g c : Clause pc) : Bool :=
  match g, c with
  | .cstr (.range (.var x) l' u'), .cstr (.range e l u) =>
    if sameVar e = some x then
      match isExpRec x e with
      | some k =>
        if k = 0 then
          decide (l = 1 ∧ u = 1)
        else if k % 2 = 1 then
          decide (l = l'^k ∧ u = u'^k)
        else if u' < 0 then
          decide (l = u'^k ∧ u = l'^k)
        else if l' < 0 then
          decide (l = 0 ∧ u = max (l'^k) (u'^k))
        else
          decide (l = l'^k ∧ u = u'^k)
      | none => false
    else false
  | _, _ => false

theorem sameVarAndisExpRecSound {pc : pConfig} (ρ : Nat → ZMod pc.p) (e : Expr pc) (x : Nat)
  (k : Nat)
  (h : sameVar e = some x) (h' : isExpRec x e = some k) :
  e.eval ρ = (ρ x)^k := by
  induction e generalizing x k <;> simp only [sameVar] at h
  · injection h
    subst x
    simp only [Expr.eval]
    unfold isExpRec at h'
    simp only [decide_true, ↓reduceIte, Option.some.injEq] at h'
    rw[← h']
    symm
    exact pow_one (ρ _)
  · contradiction
  · simp only [isExpRec] at h'
    contradiction
  · contradiction
  · split at h
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      simp only [isExpRec] at h'
      split at h'
      · rcases h with ⟨ h1, h2 ⟩
        rename_i ih1 ih2 x5 x4 x3 y1 heq3 heq2 x2 x1 x' y heq1 heq
        injection h'
        rename_i h'
        rw [h2] at heq3
        have ih1' := ih1 _ _ heq3 heq1
        rw [← h1, h2] at heq2
        have ih2' := ih2 _ _ heq2 heq
        simp only [Expr.eval] at ih1' ih2' ⊢
        rw [ih1', ih2']
        rw [← pow_add, h']
      · contradiction
    · contradiction

theorem sameVarAndisExpRecSound' {pc : pConfig} (ρ : Nat → ZMod pc.p)
  (e : Expr pc) (x : Nat) (k : Nat)
  (h : sameVar e = some x) (h' : isExpRec x e = some k) :
  e.evalInt ρ = (toSigned (ρ x))^k := by
  induction e generalizing x k <;> simp only [sameVar] at h <;> unfold isExpRec at h'
  · injection h
    subst x
    simp only [decide_true, ↓reduceIte, Option.some.injEq] at h'
    rw[← h']
    rename_i n
    simp only [Expr.evalInt, pow_one (toSigned (ρ n))]
  · contradiction
  · contradiction
  · contradiction
  · split at h
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      split at h'
      · rcases h with ⟨ h1, h2 ⟩
        rename_i ih1 ih2 x5 x4 x3 y1 heq3 heq2 x2 x1 x' y heq1 heq
        injection h'
        rename_i h'
        rw [h2] at heq3
        have ih1' := ih1 _ _ heq3 heq1
        rw [← h1, h2] at heq2
        have ih2' := ih2 _ _ heq2 heq
        simp only[Expr.evalInt]
        rw [ih1', ih2']
        rw [← pow_add, h']
      · contradiction
    · contradiction


theorem ruleExpSound {pc : pConfig} (ρ : Nat → ZMod pc.p)
    (g c : Clause pc)
    (h1 : g.holds ρ) (h : ruleExp g c = true) : c.holds ρ := by
  unfold ruleExp at h
  split at h <;> try contradiction
  rename_i x u' l' e u l
  split at h <;> try contradiction
  rename_i hsame
  split at h <;> try contradiction
  rename_i k hpow
  have hEval := sameVarAndisExpRecSound' ρ e x k hsame hpow
  simp only [Clause.holds, Cstr.holds] at h1 ⊢
  simp only [Expr.evalInt] at h1
  rw [hEval]
  set z : ℤ := toSigned (ρ x)
  rcases h1 with ⟨hl, hu⟩
  split_ifs at h
  all_goals simp only [decide_eq_true_eq] at h
  · rcases h with ⟨rfl, rfl⟩
    simp_all
  · rcases h with ⟨rfl, rfl⟩
    have hkOdd : Odd k := Nat.odd_iff.mpr (by omega)
    constructor
    · exact (hkOdd.pow_le_pow).mpr hl
    · exact (hkOdd.pow_le_pow).mpr hu
  · rcases h with ⟨rfl, rfl⟩
    have hkEven : Even k := Nat.even_iff.mpr (by omega)
    constructor
    · rename_i h h1 h2 h3
      have h4 : z < 0 := by
        have hu' := le_iff_lt_or_eq.mp hu
        rcases hu' with hu1 | hu2
        · exact lt_trans hu1 h3
        · rwa [hu2]
      calc
        l' ^ k = (-l') ^ k := (hkEven.neg_pow l').symm
        _ ≤ (-z) ^ k := pow_le_pow_left₀ (by omega) (by omega) k
        _ = z ^ k := hkEven.neg_pow z
    · rename_i h h1 h2 h3
      have h4 : z < 0 := by
        have hu' := le_iff_lt_or_eq.mp hu
        rcases hu' with hu1 | hu2
        · exact lt_trans hu1 h3
        · rwa [hu2]
      calc
        z ^ k = (-z) ^ k := (hkEven.neg_pow _).symm
        _ ≤ (-u') ^ k := pow_le_pow_left₀ (by omega) (by omega) k
        _ = u' ^ k := hkEven.neg_pow _
  · rcases h with ⟨rfl, rfl⟩
    have hkEven : Even k := Nat.even_iff.mpr (by omega)
    constructor
    · rename_i h1 h2 h3 h4
      exact hkEven.pow_nonneg _
    · by_cases hz : z < 0
      · apply le_max_of_le_left
        calc
          z ^ k = (-z) ^ k := (hkEven.neg_pow z).symm
          _ ≤ (-u') ^ k := pow_le_pow_left₀ (by omega) (by omega) k
          _ = u' ^ k := hkEven.neg_pow u'
      · apply le_max_of_le_right
        exact pow_le_pow_left₀ (by omega) hu k
  · rcases h with ⟨rfl, rfl⟩
    constructor
    · rename_i h1
      exact pow_le_pow_left₀ (not_lt.mp h1) hl _
    · exact pow_le_pow_left₀ (by omega) hu k

def getRoots {pc : pConfig} :
    Expr pc → Option (Nat × List (ZMod pc.p))
  | .add (.var x) (.neg (.const v)) =>
    some (x, [v]) -- Caso base: x - v = 0
  | .mul e1 e2 => do
    let (x, vs) ← getRoots e1
    let (y, ws) ← getRoots e2
    if x = y then -- Ya comprobamos aquí que es la misma variable
      some (x, vs ++ ws)
    else
      none
  | _ => none

def ruleKnownRoots {pc : pConfig} (g1 g2 c : Cstr pc) : Bool :=
  match g1, g2, c with
  | .eqz e, .eqz (.add e' (.neg f)), .range (.var y) l u =>
    match getRoots f with
    | some (x, v :: vs) =>
      let s := toSigned v
      let ss := vs.map (toSigned)
      e = e' && x = y &&
      l = ss.foldl min s &&
      u = ss.foldl max s
    | _ => false
  | _, _, _ => false

-- Si la evaluación de la expresión es cero,
-- entonces el valor de la variable está en la lista de raíces
theorem getRootsSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (e : Expr pc) (x : Nat)
    (roots : List (ZMod pc.p))
    (h : getRoots e = some (x, roots)) :
    e.eval ρ = 0 → ρ x ∈ roots := by
  intro h'
  induction e generalizing x roots <;> unfold getRoots at h
  · contradiction
  · contradiction
  · split at h
    · injection h
      rename_i ih1 ih2 x'' x' v heq h1
      injection h1
      subst x roots
      rw[heq] at h'
      simp only [Expr.eval] at h'
      apply add_neg_eq_zero.mp at h'
      rw [h']
      exact List.mem_singleton_self _
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, Prod.exists, ↓existsAndEq,
      true_and, exists_and_left] at h
      rcases h with ⟨⟨a, vs⟩, h1, ⟨b, ws⟩, h2, h3⟩
      · subst roots
        rw [List.append_nil]
        contradiction
      · contradiction
      · contradiction
      · contradiction
    · contradiction
  · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
     Option.ite_none_right_eq_some,
     Option.some.injEq, Prod.mk.injEq, Prod.exists, ↓existsAndEq,
     true_and, exists_and_left] at h
    rcases h with ⟨⟨a, vs⟩, h1, ⟨b, ws⟩, h2, h3⟩
    · rename_i e1 e2 ih1 ih2
      simp only [Expr.eval] at h'
      rcases mul_eq_zero.mp h' with he1 | he2
      · have hh := ih1 x [] h1 he1
        simp only [List.not_mem_nil] at hh
      · have hh := ih2 x [] h2 he2
        simp only [List.not_mem_nil] at hh
    · rename_i e1 e2 ih1 ih2 head tail
      apply ih2
      · rw [List.nil_append] at h3
        rwa [h3] at h2
      · simp only [Expr.eval] at h'
        rcases mul_eq_zero.mp h' with he1 | he2
        · have hh := ih1 x [] h1 he1
          simp only [List.not_mem_nil] at hh
        · exact he2
    · rename_i e1 e2 ih1 ih2 head tail
      apply ih1
      · rw [List.append_nil] at h3
        rwa [h3] at h1
      · simp only [Expr.eval] at h'
        rcases mul_eq_zero.mp h' with he1 | he2
        · exact he1
        · have hh := ih2 x [] h2 he2
          simp only [List.not_mem_nil] at hh
    · rename_i e1 e2 ih1 ih2 head tail head' tail'
      simp only [Expr.eval] at h'
      rcases mul_eq_zero.mp h' with he1 | he2
      · have hh := ih1 x _ h1 he1
        subst roots
        exact List.mem_append_left _ hh
      · have hh := ih2 x _ h2 he2
        subst roots
        exact List.mem_append_right _ hh

theorem ruleKnownRootsSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (g1 g2 c : Cstr pc)
    (h1 : g1.holds ρ) (h2 : g2.holds ρ)
    (h : ruleKnownRoots g1 g2 c = true) :
    c.holds ρ := by
  unfold ruleKnownRoots at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rename_i g1 g2 c e f x' x v vs heq
  have hEval := getRootsSound ρ f _ (v :: vs) heq --Con esto lo demás es automático
  simp only [Cstr.holds, Expr.evalInt, Expr.eval] at h1 h2 ⊢
  apply add_neg_eq_zero.mp at h2
  rw[h2] at h1
  have h1' := hEval h1
  have hm : toSigned (ρ x) ∈
    toSigned v :: List.map toSigned vs := by
    simpa only [List.map_cons] using
    (List.mem_map.mpr ⟨ρ x, h1', rfl⟩ :
      toSigned (ρ x) ∈ List.map toSigned (v :: vs))
  exact ⟨List.min_le_of_mem hm, List.le_max_of_mem hm⟩

def ruleMult {pc : pConfig} (g1 g2 c : Cstr pc) : Bool :=
  match g1, g2, c with
  | .range e1 l1 u1, .range e2 l2 u2,
    .range (.mul e1' e2') l u =>
    let a := l1 * l2
    let b := l1 * u2
    let c := u1 * l2
    let d := u1 * u2
    e1 = e1' && e2 = e2' &&
    l = min (min a b) (min c d) &&
    u = max (max a b) (max c d)
  | _, _, _ => false

theorem mul_bounds
    {x y l1 u1 l2 u2 : ℤ}
    (h1 : l1 ≤ x ∧ x ≤ u1)
    (h2 : l2 ≤ y ∧ y ≤ u2) :
    min (min (l1 * l2) (l1 * u2))
        (min (u1 * l2) (u1 * u2)) ≤ x * y ∧
    x * y ≤
        max (max (l1 * l2) (l1 * u2))
            (max (u1 * l2) (u1 * u2)) := by
  rcases h1 with ⟨hxl, hxu⟩
  rcases h2 with ⟨hyl, hyu⟩
  simp only [min_le_iff, le_max_iff]
  constructor
  · by_cases hx : 0 ≤ x
    · by_cases hl : 0 ≤ l2
      · exact Or.inl (Or.inl (le_trans
          (mul_le_mul_of_nonneg_right hxl hl)
          (mul_le_mul_of_nonneg_left hyl hx)))
      · exact Or.inr (Or.inl (le_trans
          (mul_le_mul_of_nonpos_right hxu (by omega))
          (mul_le_mul_of_nonneg_left hyl hx)))
    · by_cases hu : 0 ≤ u2
      · exact Or.inl (Or.inr (le_trans
          (mul_le_mul_of_nonneg_right hxl hu)
          (mul_le_mul_of_nonpos_left hyu (by omega))))
      · exact Or.inr (Or.inr (le_trans
          (mul_le_mul_of_nonpos_right hxu (by omega))
          (mul_le_mul_of_nonpos_left hyu (by omega))))
  · by_cases hx : 0 ≤ x
    · by_cases hu : 0 ≤ u2
      · exact Or.inr (Or.inr (le_trans
          (mul_le_mul_of_nonneg_left hyu hx)
          (mul_le_mul_of_nonneg_right hxu hu)))
      · exact Or.inl (Or.inr (le_trans
          (mul_le_mul_of_nonneg_left hyu hx)
          (mul_le_mul_of_nonpos_right hxl (by omega))))
    · by_cases hl : 0 ≤ l2
      · exact Or.inr (Or.inl (le_trans
          (mul_le_mul_of_nonpos_left hyl (by omega))
          (mul_le_mul_of_nonneg_right hxu hl)))
      · exact Or.inl (Or.inl (le_trans
          (mul_le_mul_of_nonpos_left hyl (by omega))
          (mul_le_mul_of_nonpos_right hxl (by omega))))

theorem ruleMultSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (g1 g2 c : Cstr pc)
    (h1 : g1.holds ρ) (h2 : g2.holds ρ)
    (h : ruleMult g1 g2 c = true) :
    c.holds ρ := by
  unfold ruleMult at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  simp only [Cstr.holds, Expr.evalInt] at h1 h2 ⊢
  exact mul_bounds h1 h2

def ruleSum {pc : pConfig} (g1 g2 c : Cstr pc) : Bool :=
  match g1, g2, c with
  | .range e1 l1 u1, .range e2 l2 u2,
    .range (.add e1' e2') l u =>
    e1 = e1' && e2 = e2' &&
    l = l1 + l2 &&
    u = u1 + u2
  | _, _, _ => false

theorem ruleSumSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (g1 g2 c : Cstr pc)
    (h1 : g1.holds ρ) (h2 : g2.holds ρ)
    (h : ruleSum g1 g2 c = true) :
    c.holds ρ := by
  unfold ruleSum at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  simp only [Cstr.holds, Expr.evalInt] at h1 h2 ⊢
  exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

def ruleUpdateSignalBounds {pc : pConfig}
    (g1 g2 c : Cstr pc) : Bool :=
  match g1, g2, c with
  | .eqz (.add (.var x) (.neg e)),
    .range e' l u,
    .range (.var y) l' u' =>
    x = y && e = e' &&
    l = l' && u = u' &&
    (pc.midpoint : Int) - (pc.p : Int) ≤ l &&
    u ≤ (pc.midpoint : Int) - 1
  | _, _, _ => false

theorem evalIntToEval {pc : pConfig}
    (ρ : ℕ → ZMod pc.p) (e : Expr pc) (l u : ℤ)
    (h : l ≤ Expr.evalInt ρ e ∧ Expr.evalInt ρ e ≤ u)
    (hl : (pc.midpoint : ℤ) - (pc.p : ℤ) ≤ l)
    (hu : u ≤ (pc.midpoint : ℤ) - 1) :
    l ≤ toSigned (Expr.eval ρ e) ∧
        toSigned (Expr.eval ρ e) ≤ u := by
    have hl' : (pc.midpoint : ℤ) - (pc.p : ℤ) ≤ Expr.evalInt ρ e :=
      le_trans hl h.1
    have hu' : Expr.evalInt ρ e ≤ (pc.midpoint : ℤ) - 1 :=
      le_trans h.2 hu
    have hcast : (Expr.evalInt ρ e : ZMod pc.p) = Expr.eval ρ e := by
      clear hl' hu' h
      induction e with
      | var n =>
        simp only [Expr.evalInt, Expr.eval]
        unfold toSigned
        split
        · simp only [ZMod.natCast_val,
        ZMod.intCast_cast, ZMod.cast_id', id_eq]
        · simp only [ZMod.natCast_val, Int.cast_sub,
          ZMod.intCast_cast, ZMod.cast_id',
          id_eq, Int.cast_natCast, CharP.cast_eq_zero, sub_zero]
      | const c =>
        simp only [Expr.evalInt, Expr.eval]
        unfold toSigned
        split
        · simp only [ZMod.natCast_val,
        ZMod.intCast_cast, ZMod.cast_id', id_eq]
        · simp only [ZMod.natCast_val, Int.cast_sub,
          ZMod.intCast_cast, ZMod.cast_id',
          id_eq, Int.cast_natCast, CharP.cast_eq_zero, sub_zero]
      | add e1 e2 ih1 ih2 =>
        simp only [Expr.evalInt, Expr.eval, Int.cast_add]
        rw [ih1, ih2]
      | neg e ih =>
        simp only [Expr.eval, Expr.evalInt, Int.cast_neg]
        rw [ih]
      | mul e1 e2 ih1 ih2 =>
        simp only [Expr.evalInt, Expr.eval, Int.cast_mul]
        rw [ih1, ih2]
    have hm : pc.midpoint ≤ pc.p := by
      rw[pc.midpoint_ok]
      omega
    have hv : ((Expr.eval ρ e).val : ℤ) =
        Expr.evalInt ρ e % (pc.p : ℤ) := by
      rw [← hcast, ZMod.val_intCast]
    have heq : toSigned (Expr.eval ρ e) =
        Expr.evalInt ρ e := by
      unfold toSigned
      by_cases hn : 0 ≤ Expr.evalInt ρ e
      · have hmod : Expr.evalInt ρ e % (pc.p : ℤ) =
            Expr.evalInt ρ e := by
          apply Int.emod_eq_of_lt hn
          omega
        rw [hmod] at hv
        split <;> omega
      · have hmod : Expr.evalInt ρ e % (pc.p : ℤ) =
            Expr.evalInt ρ e + (pc.p : ℤ) := by
          rw [Int.emod_eq_add_self_emod]
          apply Int.emod_eq_of_lt <;> omega
        rw [hmod] at hv
        split <;> omega
    rw [heq]
    exact h

theorem ruleUpdateSignalBoundsSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (g1 g2 c : Cstr pc)
    (h1 : g1.holds ρ) (h2 : g2.holds ρ)
    (h : ruleUpdateSignalBounds g1 g2 c = true) :
    c.holds ρ := by
  unfold ruleUpdateSignalBounds at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, h', h''⟩
  simp only [Cstr.holds, Expr.evalInt, Expr.eval] at h1 h2 ⊢
  apply add_neg_eq_zero.mp at h1
  have h' := evalIntToEval ρ _ _ _ h2 h' h''
  rw [h1]
  exact h'

def ruleDomainPropagationParametric {pc : pConfig}
    (g : Cstr pc) (b : ZMod pc.p) : Option (Cstr pc) :=
  match g with
  | .eq (.var x) (.const a) =>
    if a ≠ b then
      some (.ne (.var x) (.const b))
    else
      none
  | _ => none

theorem ruleDomainPropagationParametricSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (g c : Cstr pc) (b : ZMod pc.p)
    (h1 : g.holds ρ) (h2 : ruleDomainPropagationParametric g b = some c) :
    c.holds ρ := by
  unfold ruleDomainPropagationParametric at h2
  split at h2 <;> try contradiction
  simp only [Cstr.holds, Expr.eval] at h1 h2 ⊢
  simp only [ne_eq, ite_not, Option.ite_none_left_eq_some, Option.some.injEq] at h2
  rcases h2 with ⟨h2, h3⟩
  rw[← h3]
  simp only [ne_eq]
  simp only [Expr.eval]
  apply add_neg_eq_zero.mp at h1
  rw[h1]
  by_contra
  apply add_neg_eq_zero.mp at this
  contradiction

def powExpr {pc : pConfig} (x : Nat) : Nat → Expr pc
  | 0 => .const 1
  | k + 1 =>
    if k = 0 then
      .var x
    else
      .mul (powExpr x k) (.var x)

def expBounds (l u : Int) (k : Nat) : Int × Int :=
  if k = 0 then
    (1, 1)
  else if k % 2 = 1 then
    (l^k, u^k)
  else if u < 0 then
    (u^k, l^k)
  else if l < 0 then
    (0, max (l^k) (u^k))
  else
    (l^k, u^k)

def ruleExpParametric {pc : pConfig}
    (g : Clause pc) (k : Nat) : Option (Clause pc) :=
  match g with
  | .cstr (.range (.var x) l u) =>
    let b := expBounds l u k
    some (.cstr (.range (powExpr x k) b.1 b.2))
  | _ => none

theorem powExprSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (x k : Nat) :
    (powExpr x k).evalInt ρ =
      (toSigned (ρ x))^k := by
  induction k with
  | zero =>
    have hp : 2 ≤ pc.p := pc.p_prime.two_le
    have hm : 1 < pc.midpoint := by
      rw [pc.midpoint_ok]
      omega
    have hv : (1 : ZMod pc.p).val = 1 :=
      ZMod.val_one'' (by omega)
    simp [powExpr, Expr.evalInt, toSigned, hv, hm]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simp [powExpr, Expr.evalInt]
    · simp only [powExpr, ite_eq_right hk, Expr.evalInt,
        ih, pow_succ]

theorem expBoundsSound
    (l u z : Int) (k : Nat)
    (h : l ≤ z ∧ z ≤ u) :
    (expBounds l u k).1 ≤ z^k ∧
    z^k ≤ (expBounds l u k).2 := by
  rcases h with ⟨hl, hu⟩
  unfold expBounds
  split_ifs
  · simp_all
  · have hk : Odd k := Nat.odd_iff.mpr (by omega)
    exact ⟨(hk.pow_le_pow).mpr hl,
           (hk.pow_le_pow).mpr hu⟩
  · have hk : Even k := Nat.even_iff.mpr (by omega)
    constructor
    · calc
        u^k = (-u)^k := (hk.neg_pow u).symm
        _ ≤ (-z)^k :=
          pow_le_pow_left₀ (by omega) (by omega) k
        _ = z^k := hk.neg_pow z
    · calc
        z^k = (-z)^k := (hk.neg_pow z).symm
        _ ≤ (-l)^k :=
          pow_le_pow_left₀ (by omega) (by omega) k
        _ = l^k := hk.neg_pow l
  · have hk : Even k := Nat.even_iff.mpr (by omega)
    constructor
    · exact hk.pow_nonneg _
    · by_cases hz : z < 0
      · apply le_max_of_le_left
        calc
          z^k = (-z)^k := (hk.neg_pow z).symm
          _ ≤ (-l)^k :=
            pow_le_pow_left₀ (by omega) (by omega) k
          _ = l^k := hk.neg_pow l
      · apply le_max_of_le_right
        exact pow_le_pow_left₀ (by omega) hu k
  · exact ⟨pow_le_pow_left₀ (by omega) hl k,
           pow_le_pow_left₀ (by omega) hu k⟩

theorem ruleExpParametricSound {pc : pConfig}
    (ρ : Nat → ZMod pc.p)
    (g c : Clause pc) (k : Nat)
    (h1 : g.holds ρ) (h2 : ruleExpParametric g k = some c) :
    c.holds ρ := by
    unfold ruleExpParametric at h2
    split at h2 <;> try contradiction
    injection h2
    rename_i g x l u h2
    have h' := powExprSound ρ x k
    subst c
    simp only [Clause.holds, Cstr.holds, Expr.evalInt] at h1 ⊢
    rw[h']
    have h'' := expBoundsSound l u (toSigned (ρ x)) k h1
    exact h''
