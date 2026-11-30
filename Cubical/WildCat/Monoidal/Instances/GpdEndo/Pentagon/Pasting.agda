open import Cubical.Foundations.Prelude

module Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Pasting where

open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.WildCat.Base using (WildCat; _[_,_])
open import Cubical.WildCat.Functor using (module WildFunctor)
open WildFunctor
open import Cubical.WildCat.AsLU2C.Instances
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Prelude.ExtraGpdLaws
open import Prelude.Shapes.PathPasting
open import Reflection.Reassoc

open NotHGpd

-- BEGIN VIBE
opaque
  -- TODO: check vibe
  tensor-unit-square : {A B C : Type}
    {a : A → A} {b : B → B} {c : C → C}
    {f : A → B} {g : B → C} {h : A → C}
    (p : f ≡ f ⋆ b) (n : b ⋆ g ≡ g ⋆ c)
    (m : f ⋆ g ≡ h) (q : h ≡ a ⋆ h)
    (u : a ≡ id) (v : b ≡ id) (w : c ≡ id)
    (unitL : u ▹ h ≡ sym q) (unitR : f ◃ v ≡ sym p)
    (nat-id : n ∙ g ◃ w ≡ v ▹ g) →
    Square (sym (p ▹ g ∙ f ◃ n) ∙ refl ∙ m ∙ (q ∙ refl)) m
      ((f ⋆ g) ◃ w) (u ▹ h)
  tensor-unit-square {f = f} {g} {h} p n m q u v w unitL unitR nat-id =
    compPath→Square (
        (f ⋆ g) ◃ w ∙ m
      ≡⟨ ∙r sym prefix ⟩
        sym (p ▹ g ∙ f ◃ n) ∙ m
      ≡⟨ sym (∙l suffix) ⟩
        sym (p ▹ g ∙ f ◃ n) ∙ m ∙ q ∙ u ▹ h
      ≡⟨ reassoc! ⟩
        (sym (p ▹ g ∙ f ◃ n) ∙ refl ∙ m ∙ (q ∙ refl)) ∙ u ▹ h
      ∎)
    where
    -- TODO: check vibe
    prefix : sym (p ▹ g ∙ f ◃ n) ≡ (f ⋆ g) ◃ w
    prefix = invUniq (
        (p ▹ g ∙ f ◃ n) ∙ (f ⋆ g) ◃ w
      ≡⟨ reassoc! ⟩
        p ▹ g ∙ f ◃ (n ∙ g ◃ w)
      ≡⟨ ∙l cong (f ◃_) nat-id ⟩
        p ▹ g ∙ f ◃ v ▹ g
      ≡⟨ ∙l cong (_▹ g) unitR ⟩
        p ▹ g ∙ sym p ▹ g
      ≡⟨ rCancel (p ▹ g) ⟩
        refl
      ∎)

    -- TODO: check vibe
    suffix : m ∙ q ∙ u ▹ h ≡ m
    suffix = ∙l ∙l unitL ∙ ∙l rCancel q ∙ sym (rUnit m)

-- Whisker the first and last squares by the moving units; the
-- middle associator contributes the same path in each row.
--
--   f ⋆ u₁ ⋆ v₁ ───────────── projected left ─────────────▶ u₀ ⋆ v₀ ⋆ k
--        │                                                        │
--      u′, v′                                                  u, v
--        │                                                        │
--        ▼              p           middle           q            ▼
--        f ─────────────────▶ g ─────────────▶ h ────────────────▶ k
--
-- The core equation replaces the three bottom edges by projected right.
opaque
  -- TODO: check vibe
  paste-pentagon : {A B : Type} {f g h k : A → B}
    {u₀ v₀ : A → A} {u₁ v₁ : B → B}
    (u : u₀ ≡ id) (u′ : u₁ ≡ id) (v : v₀ ≡ id) (v′ : v₁ ≡ id)
    {x₁ x₂ : A → B}
    (p₁ : f ⋆ u₁ ≡ x₁) (p₂ : x₁ ≡ x₂) (p₃ : x₂ ≡ u₀ ⋆ g)
    {y₁ y₂ : A → B}
    (q₁ : h ⋆ v₁ ≡ y₁) (q₂ : y₁ ≡ y₂) (q₃ : y₂ ≡ v₀ ⋆ k)
    (middle : g ≡ h) (p : f ≡ g) (q : h ≡ k) {right : f ≡ k} →
    Square (p₁ ∙ refl ∙ p₂ ∙ p₃) p (f ◃ u′) (u ▹ g) →
    Square (q₁ ∙ refl ∙ q₂ ∙ q₃) q (h ◃ v′) (v ▹ k) →
    p ∙ middle ∙ q ≡ right →
    Square
      (refl ∙ (p₁ ▹ v₁ ∙ refl ∙ p₂ ▹ v₁ ∙ p₃ ▹ v₁) ∙ refl
        ∙ (refl ∙ u₀ ◃ middle ▹ v₁ ∙ refl
          ∙ (u₀ ◃ q₁ ∙ refl ∙ u₀ ◃ q₂ ∙ u₀ ◃ q₃) ∙ refl) ∙ refl)
      right (λ i → (f ⋆ (u′ i ⋆ v′ i))) (λ i → ((u i ⋆ v i) ⋆ k))
  paste-pentagon {f = f} {k = k} {u₀ = u₀} {v₁ = v₁}
    u u′ v v′ p₁ p₂ p₃ q₁ q₂ q₃ middle p q l r core =
      transport (λ i → Square (top i) (core i)
        (λ j → f ⋆ (u′ j ⋆ v′ j)) (λ j → (u j ⋆ v j) ⋆ k))
        λ i → l i ▹ v′ i ∙ u i ◃ (middle ▹ v′ i ∙ r i)
      where
      -- TODO: check vibe
      top :
        (p₁ ∙ refl ∙ p₂ ∙ p₃) ▹ v₁ ∙ u₀ ◃ (middle ▹ v₁ ∙ q₁ ∙ refl ∙ q₂ ∙ q₃)
        ≡ refl ∙ (p₁ ▹ v₁ ∙ refl ∙ p₂ ▹ v₁ ∙ p₃ ▹ v₁) ∙ refl
          ∙ (refl ∙ u₀ ◃ middle ▹ v₁ ∙ refl
            ∙ (u₀ ◃ q₁ ∙ refl ∙ u₀ ◃ q₂ ∙ u₀ ◃ q₃) ∙ refl) ∙ refl
      top = reassoc!

module _ (K : GpdEndo) where
  private module K = GpdEndo K
  open K using () renaming (F₁ to K₁; F₂ to K₂)

  -- TODO: check vibe
  pentagon-core : {x y z w : WildCat.ob HGpdWC}
    (f : HGpdWC [ x , y ]) (g : HGpdWC [ y , z ]) (h : HGpdWC [ z , w ])
    {m : HGpdWC [ x , z ]} (p : m ≡ f ⋆ g) →
    K₁ f ◃ sym (K.F-seq g h)
      ∙ sym (K.F-seq f (g ⋆ h)) ∙ K₂ (sym p ▹ h)
    ≡ sym (K₂ p ∙ K.F-seq f g) ▹ K₁ h ∙ sym (K.F-seq m h)
  pentagon-core {x} {y} {z} {w} f g h {m} p =
      K₁ f ◃ sym (K.F-seq g h)
        ∙ sym (K.F-seq f (g ⋆ h)) ∙ K₂ (sym p ▹ h)
    ≡⟨ assoc-inf ∙ ∙r sym (symDistr (K.F-seq f (g ⋆ h)) (K₁ f ◃ K.F-seq g h)) ⟩
      sym (K.F-seq f (g ⋆ h) ∙ K₁ f ◃ K.F-seq g h) ∙ K₂ (sym p ▹ h)
    ≡⟨ sym (symDistr _ _) ⟩
      sym (K₂ (p ▹ h) ∙ K.F-seq f (g ⋆ h) ∙ K₁ f ◃ K.F-seq g h)
    ≡⟨ cong sym forward ⟩
      sym (K.F-seq m h ∙ (K₂ p ∙ K.F-seq f g) ▹ K₁ h)
    ≡⟨ symDistr _ _ ⟩
      sym (K₂ p ∙ K.F-seq f g) ▹ K₁ h ∙ sym (K.F-seq m h)
    ∎
    where
    -- TODO: check vibe
    forward :
      K₂ (p ▹ h) ∙ K.F-seq f (g ⋆ h) ∙ K₁ f ◃ K.F-seq g h
      ≡ K.F-seq m h ∙ (K₂ p ∙ K.F-seq f g) ▹ K₁ h
    forward =
        K₂ (p ▹ h) ∙ K.F-seq f (g ⋆ h) ∙ K₁ f ◃ K.F-seq g h
      ≡⟨ ∙l sym (K.F-Assoc-comp f g h) ⟩
        K₂ (p ▹ h) ∙ K.F-seq (f ⋆ g) h ∙ K.F-seq f g ▹ K₁ h
      ≡⟨ assoc-inf ∙ ∙r sym (K.F-seq-nat p refl) ⟩
        (K.F-seq m h ∙ K₂ p ▹ K₁ h) ∙ K.F-seq f g ▹ K₁ h
      ≡⟨ reassoc! ⟩
        K.F-seq m h ∙ (K₂ p ∙ K.F-seq f g) ▹ K₁ h
      ∎

  -- TODO: check vibe
  pentagon-core-whiskered : {x y z w : WildCat.ob HGpdWC}
    (f : HGpdWC [ x , y ]) (g : HGpdWC [ y , z ]) (h : HGpdWC [ z , w ])
    {m : HGpdWC [ x , z ]} (p : m ≡ f ⋆ g)
    {B : Type} (k : (K.F₀ w .fst) → B) →
    K₁ f ◃ sym (K.F-seq g h) ▹ k
      ∙ sym (K.F-seq f (g ⋆ h)) ▹ k ∙ K₂ (sym p ▹ h) ▹ k
    ≡ refl ∙ sym (K₂ p ∙ K.F-seq f g) ▹ (K₁ h ⋆ k)
      ∙ refl ∙ sym (K.F-seq m h) ▹ k ∙ refl
  pentagon-core-whiskered {x} {y} {z} {w} f g h {m} p k =
      K₁ f ◃ sym (K.F-seq g h) ▹ k
        ∙ sym (K.F-seq f (g ⋆ h)) ▹ k ∙ K₂ (sym p ▹ h) ▹ k
    ≡⟨ ∙l sym (▹-∙ {g = k} (sym (K.F-seq f (g ⋆ h))) (K₂ (sym p ▹ h)))
       ∙ sym (▹-∙ {g = k} (K₁ f ◃ sym (K.F-seq g h))
         (sym (K.F-seq f (g ⋆ h)) ∙ K₂ (sym p ▹ h))) ⟩
      (K₁ f ◃ sym (K.F-seq g h) ∙ sym (K.F-seq f (g ⋆ h)) ∙ K₂ (sym p ▹ h)) ▹ k
    ≡⟨ cong (_▹ k) (pentagon-core f g h p) ⟩
      (sym (K₂ p ∙ K.F-seq f g) ▹ K₁ h ∙ sym (K.F-seq m h)) ▹ k
    ≡⟨ reassoc! ⟩
      refl ∙ sym (K₂ p ∙ K.F-seq f g) ▹ (K₁ h ⋆ k)
        ∙ refl ∙ sym (K.F-seq m h) ▹ k ∙ refl
    ∎
-- TODO: check vibe
cancel-mapped-id : {A B : Type} {f : A → B} {a : A → A} {b : B → B}
  (p : f ≡ a ⋆ f) (q : f ≡ f ⋆ b)
  (u : a ≡ id) (v : b ≡ id)
  (unitL : u ▹ f ≡ sym p) (unitR : f ◃ v ≡ sym q) →
  Square ((sym q ∙ refl ∙ p) ∙ refl) refl (f ◃ v) (u ▹ f)
cancel-mapped-id {f = f} p q u v unitL unitR = compPath→Square (
    f ◃ v ∙ refl
  ≡⟨ ∙r unitR ⟩
    sym q ∙ refl
  ≡⟨ ∙l sym (rCancel p) ⟩
    sym q ∙ p ∙ sym p
  ≡⟨ reassoc! ⟩
    ((sym q ∙ refl ∙ p) ∙ refl) ∙ sym p
  ≡⟨ ∙l sym unitL ⟩
    ((sym q ∙ refl ∙ p) ∙ refl) ∙ u ▹ f
  ∎)

opaque
  -- TODO: check vibe
  cancel-mapped-ids : {A B : Type} {f : A → B}
    {a a′ : A → A} {b b′ : B → B}
    {p : f ⋆ b ≡ a ⋆ f} {q : f ⋆ b′ ≡ a′ ⋆ f}
    (u : a ≡ id) (v : b ≡ id) (u′ : a′ ≡ id) (v′ : b′ ≡ id) →
    Square p refl (f ◃ v) (u ▹ f) →
    Square q refl (f ◃ v′) (u′ ▹ f) →
    Square (p ▹ b′ ∙ a ◃ (refl ∙ q)) (refl ∙ refl)
      (λ i → f ⋆ (v i ⋆ v′ i)) (λ i → (u i ⋆ u′ i) ⋆ f)
  cancel-mapped-ids {f = f} {a = a} {b′ = b′} {p = p} {q} u v u′ v′ l r i =
    hcomp (λ k → λ
      { (i = i0) → p ▹ b′ ∙ a ◃ (refl ∙ q)
      ; (i = i1) → sym (lUnit (refl {x = f} ∙ refl)) k
      })
      (l i ▹ v′ i ∙ u i ◃ (refl ∙ r i))

module _ (J : GpdEndo) where
  private module J = GpdEndo J

  -- TODO: check vibe
  mapped-id : {x y : WildCat.ob HGpdWC} (f : HGpdWC [ x , y ]) →
    Square ((sym (J.str .F-seq {x} {y} {y} f id) ∙ refl ∙ J.str .F-seq {x} {x} {y} id f) ∙ refl)
      (refl {x = J.str .F-hom {x} {y} f})
      (J.str .F-hom {x} {y} f ◃ J.str .F-id {y}) (J.str .F-id {x} ▹ J.str .F-hom {x} {y} f)
  mapped-id {x} {y} f =
    cancel-mapped-id
      {f = J.str .F-hom {x} {y} f}
      {a = J.str .F-hom {x} {x} id} {b = J.str .F-hom {y} {y} id}
      (J.str .F-seq {x} {x} {y} id f) (J.str .F-seq {x} {y} {y} f id)
      (J.str .F-id {x}) (J.str .F-id {y}) (J.F-IdL {x = x} {y = y} f) (J.F-IdR {x = x} {y = y} f)

-- Compare the boundaries separately from the proof filling them.
-- TODO: check vibe
record PathFrame : Type₁ where
  field
    family : I → Type
    first : family i0
    last : family i1

open PathFrame
-- TODO: check vibe
Fill : PathFrame → Type
Fill b = PathP (b .family) (b .first) (b .last)

-- TODO: check vibe
packFrame : {A : Type} {a b c d : A}
  {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
  → Square p q r s → Σ PathFrame Fill
packFrame {p = p} {q} {r} {s} sq =
  record { family = λ i → r i ≡ s i ; first = p ; last = q } , sq

-- The horizontal edges keep their pasting syntax for the boundary comparison.
-- TODO: check vibe
record PastingFrame : Type₁ where
  field
    A : Type
    a₀₀ a₀₁ a₁₀ a₁₁ : A
    top : PathTree a₀₀ a₀₁
    bottom : PathTree a₁₀ a₁₁
    lhs : a₀₀ ≡ a₁₀
    rhs : a₀₁ ≡ a₁₁

-- TODO: check vibe
evalFrame : PastingFrame → PathFrame
evalFrame s = record
  { family = λ i → s .PastingFrame.lhs i ≡ s .PastingFrame.rhs i
  ; first = evalPasting (s .PastingFrame.top)
  ; last = evalPasting (s .PastingFrame.bottom)
  }
-- END VIBE
