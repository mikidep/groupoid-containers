{-
  Goal-directed front end to Prelude.Reassoc.

    reassoc!                 -- the normal forms are definitionally equal
    reassoc-with proof       -- supply a proof between the normal forms
    reassoc-on lhs rhs proof -- also specify the endpoints (e.g. in a where block)

  Recognises composition, reflexivity and congruence, including transparent
  wrappers such as whiskering and a functor's action on paths. Other paths are
  atoms. Like Prelude.Reassoc, this does not itself cancel inverse paths.
  Supplied proofs use Prelude.Reassoc's normal forms: right-associated paths
  with a final refl. See Reflection.ReassocTests for regression examples.

  -- BEGIN VIBE
  Shared paths remain opaque on the first attempt. For equalities between
  projections of the same name, try the typed normalised view first. This
  avoids rechecking the enclosing records at each whiskering. The normalised
  view also recognises inline symmetry; explicit witnesses retain their
  original normal forms.
  -- END VIBE
-}
module Reflection.Reassoc where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_$_; flip)
open import Cubical.Data.List.Base using (List; []; _∷_; [_]; _++_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Reflection.Helpers.Base
open import Reflection.Reassoc.Syntax using (sameSyntax)
import Agda.Builtin.Reflection as R
import Prelude.Reassoc as Q

private
  Arrow : ∀ {ℓ ℓ′} → Type ℓ → Type ℓ′ → Type (ℓ-max ℓ ℓ′)
  Arrow A B = A → B

  -- Infer the path's type before checking the reflected function, which is
  -- often an unannotated lambda. The opposite order creates large families
  -- of higher-order metavariables for nested whiskering of function paths.
  congTerm : ∀ {ℓ ℓ′} {A : Type ℓ} {B : Type ℓ′} {x y : A}
    (p : Q.Term x y) (f : A → B) → Q.Term (f x) (f y)
  congTerm p f = Q.cong′ f p

  visible : List (R.Arg R.Term) → List R.Term
  visible [] = []
  visible (varg t ∷ ts) = t ∷ visible ts
  visible (_ ∷ ts) = visible ts

  -- Unfold notation, but do not erase the operations we want to reify.
  inspect : R.Term → R.TC R.Term
  inspect t = R.runSpeculative (
    R.noConstraints (R.withReduceDefs
      (false , quote _∙_ ∷ quote refl ∷ quote cong ∷ quote congS ∷
        quote cong₂ ∷ quote sym ∷ []) (R.reduce t)) >>= λ t′ →
    R.returnTC (t′ , false))

  pathEnds : R.Type → R.TC (R.Term × R.Term)
  pathEnds (R.meta m _) = R.blockTC (R.blockerMeta m)
  pathEnds (R.def n args)
    with R.primQNameEquality n (quote PathP) | R.primQNameEquality n (quote _≡_) | visible args
  ... | true | _ | _ ∷ p ∷ q ∷ [] = R.returnTC (p , q)
  ... | _ | true | p ∷ q ∷ [] = R.returnTC (p , q)
  ... | _ | _ | _ = R.typeError [ R.strErr "reassoc: expected an equality between paths" ]
  pathEnds t = R.typeError
    (R.strErr "reassoc: expected an equality between paths, got " ∷ R.termErr t ∷ [])

  -- Rechecking a reflected goal with reduce creates many redundant metas.
  -- inferType already gives its elaborated _≡_ or PathP application.
  endpoints : R.Term → R.TC (R.Term × R.Term)
  -- BEGIN VIBE
  endpoints t@(R.def n (harg _ ∷ harg _ ∷ harg x ∷ harg _ ∷ harg z ∷ varg _ ∷ varg _ ∷ [])) =
    if R.primQNameEquality n (quote _∙_) then R.returnTC (x , z) else R.inferType t >>= pathEnds
  -- END VIBE
  endpoints t = R.inferType t >>= pathEnds

  -- Some goals hide their composites in record projections or pattern
  -- lambdas. Normalise the inferred type only as a fallback, preserving ∙
  -- so that it is not expanded into hcomp. Unlike reduce on a reflected
  -- endpoint, this does not re-elaborate those pattern lambdas without an
  -- expected type.
  normalisedType : R.Term → R.TC R.Type
  normalisedType t = R.withReduceDefs (false , [ quote _∙_ ])
    (R.withNormalisation true (R.inferType t))

  reflexive : R.Term → R.TC Bool
  reflexive (R.meta m _) = R.blockTC (R.blockerMeta m)
  reflexive t = R.catchTC
    (R.runSpeculative
      (R.noConstraints (R.unify t (R.def (quote refl) [])) >>
        R.returnTC (true , false)))
    (R.returnTC false)

  atom : R.Term → R.Term
  atom p = R.con (quote Q.↑_) (p v∷ [])

  -- A projection from an inferred record may be stuck until its implicit
  -- record argument is solved. Do not freeze such a path as an atom.
  mutual
    waitForMetas : R.Term → R.TC Unit
    waitForMetas (R.meta m _) = R.blockTC (R.blockerMeta m)
    waitForMetas (R.var _ args) = waitForArgs args
    waitForMetas (R.def _ args) = waitForArgs args
    waitForMetas (R.con _ args) = waitForArgs args
    waitForMetas (R.lam _ (R.abs _ t)) = waitForMetas t
    waitForMetas (R.pi (R.arg _ a) (R.abs _ b)) = waitForMetas a >> waitForMetas b
    waitForMetas (R.agda-sort (R.set t)) = waitForMetas t
    waitForMetas (R.agda-sort (R.prop t)) = waitForMetas t
    waitForMetas _ = R.returnTC tt

    waitForArgs : List (R.Arg R.Term) → R.TC Unit
    waitForArgs [] = R.returnTC tt
    waitForArgs (R.arg _ t ∷ ts) = waitForMetas t >> waitForArgs ts

  mapPath : R.Term → R.Term → R.Term
  mapPath f p = R.def (quote congTerm) (p v∷ f v∷ [])

  below : ℕ → ℕ → Bool
  below _ zero = false
  below zero (suc _) = true
  below (suc n) (suc m) = below n m

  sameNat : ℕ → ℕ → Bool
  sameNat zero zero = true
  sameNat (suc n) (suc m) = sameNat n m
  sameNat _ _ = false

  cannotFactor : ∀ {ℓ} {A : Type ℓ} → R.TC A
  cannotFactor = R.typeError [ R.strErr "reassoc: not a non-dependent congruence" ]

  -- Remove k free binders, failing if the term depends on any of them.
  mutual
    strengthen : ℕ → ℕ → R.Term → R.TC R.Term
    strengthen k d (R.var n args) =
      (if below n d then R.returnTC n else
       if below n (d + k) then cannotFactor else R.returnTC (n ∸ k)) >>= λ n′ →
      liftTC (R.var n′) (strengthenArgs k d args)
    strengthen k d (R.def n args) = liftTC (R.def n) (strengthenArgs k d args)
    strengthen k d (R.con n args) = liftTC (R.con n) (strengthenArgs k d args)
    strengthen k d (R.meta n args) = liftTC (R.meta n) (strengthenArgs k d args)
    strengthen k d (R.lam i (R.abs s t)) =
      liftTC (λ t′ → R.lam i (R.abs s t′)) (strengthen k (suc d) t)
    strengthen k d (R.pi (R.arg i a) (R.abs s b)) =
      strengthen k d a >>= λ a′ →
      liftTC (λ b′ → R.pi (R.arg i a′) (R.abs s b′)) (strengthen k (suc d) b)
    strengthen k d (R.agda-sort (R.set t)) =
      liftTC (λ t′ → R.agda-sort (R.set t′)) (strengthen k d t)
    strengthen k d (R.agda-sort (R.prop t)) =
      liftTC (λ t′ → R.agda-sort (R.prop t′)) (strengthen k d t)
    strengthen _ _ (R.pat-lam _ _) = cannotFactor
    strengthen _ _ t = R.returnTC t

    strengthenArgs : ℕ → ℕ → List (R.Arg R.Term) → R.TC (List (R.Arg R.Term))
    strengthenArgs _ _ [] = R.returnTC []
    strengthenArgs k d (R.arg i t ∷ ts) =
      strengthen k d t >>= λ t′ →
      liftTC (R.arg i t′ ∷_) (strengthenArgs k d ts)

  data Variation : Type where
    constant : Variation
    varying : R.Term → Variation

  merge : Variation → Variation → R.TC Variation
  merge constant q = R.returnTC q
  merge p constant = R.returnTC p
  merge (varying p) (varying q) =
    -- BEGIN VIBE
    if sameSyntax p q then R.returnTC (varying p) else
    -- END VIBE
    R.runSpeculative (R.noConstraints (R.unify p q) >> R.returnTC (varying p , false))

  -- BEGIN VIBE
  -- An inlined sym may be inside the whisker, e.g. λ i x → g (p (~ i) x).
  -- Remember the orientation when abstracting over the interval argument.
  -- TODO: check vibe
  data Direction : Type where
    forward backward unrelated : Direction

  -- TODO: check vibe
  direction : ℕ → R.Arg R.Term → Direction
  direction d (varg (R.var n [])) = if sameNat d n then forward else unrelated
  direction d (varg (R.def neg (varg (R.var n []) ∷ []))) =
    if R.primQNameEquality neg (quote ~_) then
      (if sameNat d n then backward else unrelated)
    else unrelated
  direction _ _ = unrelated

  -- TODO: check vibe
  intervalArgs : ℕ → List (R.Arg R.Term)
    → R.TC (List (R.Arg R.Term) × Bool × List (R.Arg R.Term))
  intervalArgs _ [] = cannotFactor
  intervalArgs d (a ∷ args) with direction d a
  ... | forward = R.returnTC ([] , false , args)
  ... | backward = R.returnTC ([] , true , args)
  ... | unrelated = liftTC (λ { (before , rev , after) → a ∷ before , rev , after })
      (intervalArgs d args)
  -- END VIBE

  -- INLINE cong/whiskering is often reflected as λ i → f (p i).
  -- Factor p out, reusing the interval binder as the argument of f. Tracking
  -- binder depth also handles function-valued paths and implicit lambdas.
  mutual
    occurs : ℕ → R.Term → Bool
    occurs d (R.var n args) = if sameNat n d then true else occursArgs d args
    occurs d (R.def _ args) = occursArgs d args
    occurs d (R.con _ args) = occursArgs d args
    occurs d (R.meta _ args) = occursArgs d args
    occurs d (R.lam _ (R.abs _ t)) = occurs (suc d) t
    occurs d (R.pi (R.arg _ a) (R.abs _ b)) =
      if occurs d a then true else occurs (suc d) b
    occurs d (R.agda-sort (R.set t)) = occurs d t
    occurs d (R.agda-sort (R.prop t)) = occurs d t
    occurs _ (R.pat-lam _ _) = true
    occurs _ _ = false

    occursArgs : ℕ → List (R.Arg R.Term) → Bool
    occursArgs _ [] = false
    occursArgs d (R.arg _ t ∷ ts) = if occurs d t then true else occursArgs d ts

  mutual
    scan : ℕ → ℕ → R.Term → R.TC (Variation × R.Term)
    scan zero _ _ = cannotFactor
    scan (suc fuel) d t =
      -- Most implicit arguments are constant, including large type indices.
      if occurs d t then scanDependent fuel d t else R.returnTC (constant , t)

    scanDependent : ℕ → ℕ → R.Term → R.TC (Variation × R.Term)
    scanDependent fuel d (R.var n args) =
      if sameNat n d then cannotFactor else scanApp fuel d (R.var n) args
    scanDependent fuel d (R.def n args) = scanApp fuel d (R.def n) args
    scanDependent fuel d (R.con n args) = scanApp fuel d (R.con n) args
    scanDependent fuel d (R.meta n args) = scanApp fuel d (R.meta n) args
    scanDependent fuel d (R.lam i (R.abs s t)) =
      liftTC (λ { (p , t′) → p , R.lam i (R.abs s t′) }) (scan fuel (suc d) t)
    scanDependent _ _ _ = cannotFactor

    scanApp : ℕ → ℕ → (List (R.Arg R.Term) → R.Term) → List (R.Arg R.Term)
      → R.TC (Variation × R.Term)
    scanApp fuel d head args =
      -- BEGIN VIBE
      (intervalArgs d args >>= λ { (before , rev , after) →
        strengthen (suc d) 0 (head before) >>= λ t →
        let p = if rev then R.def (quote sym) (t v∷ []) else t in
        -- END VIBE
        -- This is only a test: discard its temporary elaboration state.
        R.runSpeculative
          (R.noConstraints (endpoints p) >> R.returnTC (tt , false)) >>
        scanArgs fuel d after >>= λ { (q , after′) →
        merge (varying p) q >>= λ variation →
        R.returnTC (variation , R.var d after′) } })
      <|> liftTC (λ { (p , args′) → p , head args′ }) (scanArgs fuel d args)

    scanArgs : ℕ → ℕ → List (R.Arg R.Term)
      → R.TC (Variation × List (R.Arg R.Term))
    scanArgs _ _ [] = R.returnTC (constant , [])
    scanArgs fuel d (R.arg i t ∷ ts) =
      scan fuel d t >>= λ { (p , t′) →
      scanArgs fuel d ts >>= λ { (q , ts′) →
      merge p q >>= λ variation →
      R.returnTC (variation , R.arg i t′ ∷ ts′) } }

  shared : R.Term → List R.Term → Bool
  shared _ [] = false
  shared p (q ∷ qs) = if sameSyntax p q then true else shared p qs

  -- Only split visible concatenations. A common subtree may remain an atom,
  -- even when it hides a composite under several functors or whiskers.
  frontier : ℕ → R.Term → List R.Term
  frontier zero p = [ p ]
  frontier (suc fuel) p@(R.def n args) with R.primQNameEquality n (quote _∙_) | visible args
  ... | true | q ∷ r ∷ [] = frontier fuel q ++ frontier fuel r
  ... | _ | _ = [ p ]
  frontier _ p = [ p ]

  -- Reuse the already elaborated carriers of a mapped path. Leaving these
  -- as fresh implicit metas makes checking nested function paths expensive.
  -- BEGIN VIBE
  -- TODO: check vibe
  inferCarrier : R.Term → R.TC (R.Term × R.Term)
  inferCarrier p = R.noConstraints (R.inferType p) >>= λ where
    (R.def n (harg ℓ ∷ harg A ∷ _)) →
      if R.primQNameEquality n (quote _≡_) then R.returnTC (ℓ , A) else cannotFactor
    (R.def n (harg ℓ ∷ varg (R.lam _ (R.abs _ A)) ∷ _)) →
      if R.primQNameEquality n (quote PathP) then
        liftTC (ℓ ,_) (strengthen 1 0 A) else cannotFactor
    _ → cannotFactor

  -- TODO: check vibe
  pathType : R.Term → R.TC (R.Term × R.Term)
  pathType p@(R.def n (harg ℓ ∷ harg A ∷ _)) =
    if R.primQNameEquality n (quote _∙_) then R.returnTC (ℓ , A) else inferCarrier p
  pathType p = inferCarrier p
  -- END VIBE

  hiddenArg : R.Term → R.Arg R.Term
  hiddenArg t = R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-ω)) t

  -- BEGIN VIBE
  -- An enclosing composition knows the target carrier even when its
  -- argument is a lambda. Delay inference until we need a congruence.
  -- TODO: check vibe
  Carrier = R.TC (R.Term × R.Term)

  -- Supplying just the carriers is not enough for a tree of refl′ nodes:
  -- none of those nodes determines the input to the reflected function.
  -- TODO: check vibe
  typedMapPath : Bool → Carrier → R.Term → R.Term → R.Term → R.TC R.Term
  typedMapPath pin expected f p p′ =
    pathType p >>= λ { (ℓ , A) →
    (expected <|> R.returnTC (R.unknown , R.unknown)) >>= λ { (ℓ′ , B) →
    (if pin then (endpoints p >>= λ { (x , y) → R.returnTC (hiddenArg x ∷ hiddenArg y ∷ []) })
     else R.returnTC []) >>= λ indices →
    R.returnTC (R.def (quote congTerm)
      (hiddenArg ℓ ∷ hiddenArg ℓ′ ∷ hiddenArg A ∷ hiddenArg B ∷
       indices ++ (p′ v∷ f v∷ []))) } }

-- The surface pass keeps inverses atomic, in particular for reassoc-with.
-- Only the normalised pass needs to reconstruct fully inlined whiskers.
private module Reify (typed : Bool) where
  -- Fuel bounds unfolding of user definitions, not just the surface syntax.
  mutual
    reify : List R.Term → ℕ → R.Term → R.TC R.Term
    reify frozen fuel p = reifyAt frozen fuel (pathType p) p

    -- TODO: check vibe
    reifyAt : List R.Term → ℕ → Carrier → R.Term → R.TC R.Term
    reifyAt _ zero _ _ = R.typeError [ R.strErr "reassoc: path expression is too deeply nested" ]
    reifyAt frozen fuel expected p =
      if shared p frozen then leaf p else expand frozen fuel expected p

    expand : List R.Term → ℕ → Carrier → R.Term → R.TC R.Term
    expand _ zero _ _ = R.typeError [ R.strErr "reassoc: path expression is too deeply nested" ]
    expand frozen (suc fuel) expected p@(R.lam _ _) = reifyHead frozen fuel expected p p
    expand frozen (suc fuel) expected p@(R.var _ _) = leaf p
    -- reduce rechecks its argument: avoid repeatedly checking entire composites.
    expand frozen (suc fuel) expected p@(R.def n _) =
      let head = reifyHead frozen fuel expected p in
      if R.primQNameEquality n (quote _∙_) then head p else
      if R.primQNameEquality n (quote cong) then head p else
      if R.primQNameEquality n (quote congS) then head p else
      if R.primQNameEquality n (quote cong₂) then head p else
      if R.primQNameEquality n (quote refl) then head p else
      if R.primQNameEquality n (quote sym) then head p else
      inspect p >>= head
    expand frozen (suc fuel) expected p = inspect p >>= reifyHead frozen fuel expected p

    reifyHead : List R.Term → ℕ → Carrier → R.Term → R.Term → R.TC R.Term
    reifyHead frozen fuel expected original (R.def n args) =
      (if R.primQNameEquality n (quote _∙_) then composition (visible args) else
      if R.primQNameEquality n (quote refl) then R.returnTC (R.con (quote Q.refl′) []) else
      if R.primQNameEquality n (quote cong) then congruence (visible args) else
      if R.primQNameEquality n (quote congS) then congruence (visible args) else
      if R.primQNameEquality n (quote cong₂) then binary (visible args) else
      if R.primQNameEquality n (quote sym) then (if typed then inverse (visible args) else leaf original) else
      leaf original)
      where
      -- TODO: check vibe
      inverse : List R.Term → R.TC R.Term
      inverse (p ∷ []) = reifyAt frozen fuel expected p >>= λ p′ →
        R.returnTC (R.con (quote Q.sym′) (p′ v∷ []))
      inverse _ = leaf original

      -- TODO: check vibe
      carrier : List (R.Arg R.Term) → Carrier
      carrier (harg ℓ ∷ harg A ∷ _) = R.returnTC (ℓ , A)
      carrier _ = expected

      composition : List R.Term → R.TC R.Term
      composition (p ∷ q ∷ []) =
        reifyAt frozen fuel (carrier args) p >>= λ p′ →
        reifyAt frozen fuel (carrier args) q >>= λ q′ →
        R.returnTC (R.con (quote Q._∙′_) (p′ v∷ q′ v∷ []))
      composition _ = leaf original

      congruence : List R.Term → R.TC R.Term
      congruence (f ∷ p ∷ []) = reify frozen fuel p >>= mapped expected original f p
      congruence _ = leaf original

      binary : List R.Term → R.TC R.Term
      binary (f ∷ p ∷ q ∷ []) =
        reflexive p >>= λ pRefl →
        if pRefl then (
          endpoints p >>= λ { (x , _) →
          reify frozen fuel q >>= mapped expected original (R.def (quote _$_) (f v∷ x v∷ [])) q })
        else (
          reflexive q >>= λ qRefl →
          if qRefl then (
            endpoints q >>= λ { (y , _) →
            reify frozen fuel p >>= mapped expected original (R.def (quote flip) (f v∷ y v∷ [])) p })
          else leaf original)
      binary _ = leaf original
    reifyHead frozen fuel expected original (R.lam R.visible (R.abs _ body)) =
      (scan fuel 0 body >>= λ where
        (varying p , R.var zero []) → reifyAt frozen fuel expected p
        (varying p , body′) →
          reify frozen fuel p >>= mapped expected original (vlam "x" body′) p
        (constant , _) → R.returnTC (R.con (quote Q.refl′) []))
      <|> leaf original
    reifyHead _ _ _ original _ = leaf original

    -- A congruence of one atom is still one atom. Keeping its original
    -- elaborated term avoids rebuilding nested whiskers and their implicit
    -- category arguments. Congruences over composites still distribute.
    mapped : Carrier → R.Term → R.Term → R.Term → R.Term → R.TC R.Term
    mapped expected original f p p′@(R.con n _) =
      if R.primQNameEquality n (quote Q.↑_) then leaf original else
      if R.primQNameEquality n (quote Q.refl′) then R.returnTC p′ else
      buildMap expected original f p p′
    mapped expected original f p p′ = buildMap expected original f p p′

    -- TODO: check vibe
    buildMap : Carrier → R.Term → R.Term → R.Term → R.Term → R.TC R.Term
    buildMap expected original f p p′ =
      typedMapPath typed (if typed then expected <|> pathType original else pathType original) f p p′
        <|> R.returnTC (mapPath f p′)

    leaf : R.Term → R.TC R.Term
    leaf p = waitForMetas p >> R.returnTC (atom p)

reassocMacro : R.Term → R.Term → R.TC Unit
reassocMacro proof hole = R.withNormalisation false (
  ((R.inferType hole >>= ends) <|> (normalisedType hole >>= ends)) >>= λ { (p , q) →
    if hiddenComposite p q then normal <|> surface p q else surface p q <|> normal })
  where
  -- TODO: check vibe
  ends : R.Type → R.TC (R.Term × R.Term)
  ends ty = waitForMetas ty >> pathEnds ty

  -- For two applications of the same wrapper (e.g. record projections),
  -- reducing once is cheaper than reconstructing each enclosing record.
  -- TODO: check vibe
  hiddenComposite : R.Term → R.Term → Bool
  hiddenComposite (R.def n _) (R.def m _) =
    if R.primQNameEquality n (quote _∙_) then false else
    if R.primQNameEquality n (quote cong) then false else
    if R.primQNameEquality n (quote congS) then false else
    if R.primQNameEquality n (quote cong₂) then false else
    if R.primQNameEquality n (quote sym) then false else R.primQNameEquality n m
  hiddenComposite _ _ = false

  -- TODO: check vibe
  attempt : Bool → List R.Term → List R.Term → R.Term → R.Term → R.TC Unit
  attempt typed frozenP frozenQ p q =
    Reify.reify typed frozenP 256 p >>= λ p′ →
    Reify.reify typed frozenQ 256 q >>= λ q′ →
    R.noConstraints (R.unify hole (R.def (quote Q.reassoc) (p′ v∷ q′ v∷ proof v∷ [])))

  -- TODO: check vibe
  surface : R.Term → R.Term → R.TC Unit
  surface p q = attempt false (frontier 256 q) (frontier 256 p) p q <|> attempt false [] [] p q

  -- TODO: check vibe
  normal : R.TC Unit
  normal = normalisedType hole >>= ends >>= λ { (p , q) →
    attempt true [] [] p q <|> surface p q }

open Reify false using (reify)
-- END VIBE

-- Generate a function whose ordinary argument is the normal-form witness.
-- Quoting that witness as a macro argument elaborates it too early: the
-- implicit prefixes in expressions such as ∙l ∙l (shuffleSymL refl) then
-- have no expected type. Establish a non-dependent arrow first, so its
-- codomain can be inferred from the goal without depending on the witness.
-- Commit this constraint before possibly blocking on the goal's type.
reassocWithMacro : R.Term → R.TC Unit
reassocWithMacro hole = R.withNormalisation false (
  R.checkType hole (R.def (quote Arrow) (R.unknown v∷ R.unknown v∷ [])) >>
  R.commitTC >>
  (solve (R.inferType hole) <|> solve (normalisedType hole)))
  where
  solve : R.TC R.Type → R.TC Unit
  solve ty = ty >>= λ where
    (R.meta m _) → R.blockTC (R.blockerMeta m)
    (R.pi dom (R.abs _ ty)) →
      waitForMetas ty >> pathEnds ty >>= λ { (p , q) →
      strengthen 1 0 p >>= λ p →
      strengthen 1 0 q >>= λ q →
      reify [] 256 p >>= λ p′ →
      reify [] 256 q >>= λ q′ →
      R.noConstraints (R.unify hole (R.def (quote Q.reassoc) (p′ v∷ q′ v∷ []))) }
    _ → R.typeError [ R.strErr "reassoc-with: expected a normal-form proof argument" ]

macro
  reassoc! : R.Term → R.TC Unit
  reassoc! = reassocMacro (R.def (quote refl) [])

  reassoc-with : R.Term → R.TC Unit
  reassoc-with = reassocWithMacro

  reassoc-on : R.Term → R.Term → R.Term → R.TC Unit
  reassoc-on p q hole =
    R.checkType hole (R.def (quote Arrow)
      (R.unknown v∷ R.def (quote _≡_) (p v∷ q v∷ []) v∷ [])) >>
    reassocWithMacro hole
