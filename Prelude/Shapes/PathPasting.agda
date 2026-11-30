{-# OPTIONS -WnoUnsupportedIndexedMatch #-}

open import Cubical.Foundations.Prelude

module Prelude.Shapes.PathPasting where

open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Prelude.Reassoc

-- A homogeneous pasting retains its concatenations after projection.
-- Its carrier stays in Type ℓ, so we can compare pasting shapes by a path.
data PathTree {ℓ} {A : Type ℓ} : A → A → Type ℓ where
  edge : {x y : A} → x ≡ y → PathTree x y
  _◇_ : {x y z : A} → PathTree x y → PathTree y z → PathTree x z
  reverse-edge : {x y : A} → PathTree x y → PathTree y x

infixr 20 _◇_

evalPasting : ∀ {ℓ} {A : Type ℓ} {x y : A} → PathTree x y → x ≡ y
evalPasting (edge p) = p
evalPasting (p ◇ q) = evalPasting p ∙ evalPasting q
evalPasting (reverse-edge p) = sym (evalPasting p)

projectPasting : ∀ {ℓ ℓ′} {A : Type ℓ} {B : Type ℓ′} {x y : A}
  (f : A → B) → Term x y → PathTree (f x) (f y)
projectPasting f refl′ = edge refl
projectPasting f (↑ p) = edge (cong f p)
projectPasting f (p ∙′ q) = projectPasting f p ◇ projectPasting f q
projectPasting f (cong′ g p) = projectPasting (λ x → f (g x)) p
projectPasting f (sym′ p) = reverse-edge (projectPasting f p)

-- Map the atoms, retaining the shape of the pasted path.
mapPasting : ∀ {ℓ ℓ′} {A : Type ℓ} {B : Type ℓ′} {x y : A}
  (f : A → B) → Term x y → f x ≡ f y
mapPasting f p = evalPasting (projectPasting f p)

cong-embed : ∀ {ℓ ℓ′} {A : Type ℓ} {B : Type ℓ′} {x y : A}
  (f : A → B) (p : Term x y) → cong f (embed p) ≡ mapPasting f p
cong-embed f refl′ = refl
cong-embed f (↑ p) = refl
cong-embed f (p ∙′ q) =
  congFunct f (embed p) (embed q) ∙ cong₂ _∙_ (cong-embed f p) (cong-embed f q)
cong-embed f (cong′ g p) = cong-embed (λ x → f (g x)) p
cong-embed f (sym′ p) = cong sym (cong-embed f p)
