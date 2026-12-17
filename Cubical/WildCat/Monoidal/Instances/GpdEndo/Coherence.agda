-- BEGIN VIBE
open import Cubical.LU2C.Base using (_[_,_]; module Not2C)
open import Cubical.WildCat.Instances.Types using (TypeCat)
-- END VIBE
open import Cubical.Foundations.Prelude

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Coherence (ℓ : Level) where

open import Cubical.WildCat.Base using (WildCat)
open import Cubical.WildCat.AsLU2C.Instances
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
-- END VIBE
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Prelude.Reassoc using (Term; embed)
open import Prelude.Shapes.PathPasting
open import Prelude.Square using (funExtSquare)

-- BEGIN VIBE
open NotWC (TypeCat ℓ)
-- Compare the boundaries separately from the proof filling them.
-- TODO: check vibe
record PathFrame : Type (ℓ-suc ℓ) where
  field
    family : I → Type ℓ
    first : family i0
    last : family i1

open PathFrame
-- TODO: check vibe
Fill : PathFrame → Type ℓ
Fill b = PathP (b .family) (b .first) (b .last)

-- TODO: check vibe
packFrame : {A : Type ℓ} {a b c d : A}
  {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
  → Square p q r s → Σ PathFrame Fill
packFrame {p = p} {q} {r} {s} sq =
  record { family = λ i → r i ≡ s i ; first = p ; last = q } , sq

-- The horizontal edges keep their pasting syntax for the boundary comparison.
-- TODO: check vibe
record PastingFrame : Type (ℓ-suc ℓ) where
  field
    A : Type ℓ
    a₀₀ a₀₁ a₁₀ a₁₁ : A
    top : PathTree a₀₀ a₀₁
    bottom : PathTree a₁₀ a₁₁
    lhs : a₀₀ ≡ a₁₀
    rhs : a₀₁ ≡ a₁₁

-- TODO: check vibe
evalFrame : PastingFrame → PathFrame
evalFrame s = record where
  family = λ i → s .PastingFrame.lhs i ≡ s .PastingFrame.rhs i
  first = evalPasting (s .PastingFrame.top)
  last = evalPasting (s .PastingFrame.bottom)

module _ {F G : GpdEndo} where
  private
    module F = GpdEndo F
    module G = GpdEndo G
    open F using (F₁)
    open G using () renaming (F₁ to G₁)

  opaque
    -- TODO: check vibe
    componentPath : {α β : GpdEndoTrans F G}
      (ob : GpdEndoTrans.N-ob α ≡ GpdEndoTrans.N-ob β)
      (hom : ∀ {x y} (f : HGpd [ x , y ]) →
        PathP (λ i → F₁ f ⋆ ob i y ≡ ob i x ⋆ G₁ f)
          (GpdEndoTrans.N-hom α {x} {y} f) (GpdEndoTrans.N-hom β {x} {y} f))
      → α ≡ β
    componentPath {α} {β} = PseudonatTrans≡ {C = HGpd} {HGpd} {F = F} {G} {α} {β}

  private
    -- TODO: check vibe
    at : (X : hGpd) → GpdEndoTrans F G → HGpd [ F.F₀ X , G.F₀ X ]
    at X η = GpdEndoTrans.N-ob η X

  -- TODO: check vibe
  objectFrame : {a b c d : GpdEndoTrans F G}
    (p : Term a b) (q : Term c d) (r : a ≡ c) (s : b ≡ d)
    → hGpd → PastingFrame
  objectFrame {a} {b} {c} {d} p q r s X = record where
    A = HGpd [ F.F₀ X , G.F₀ X ]
    a₀₀ = at X a
    a₀₁ = at X b
    a₁₀ = at X c
    a₁₁ = at X d
    top = projectPasting (at X) p
    bottom = projectPasting (at X) q
    lhs = cong (at X) r
    rhs = cong (at X) s

  opaque
    -- Compare the projected edges before their concatenations are evaluated.
    -- TODO: check vibe
    pastingSquare : {a b c d : GpdEndoTrans F G}
      (p : Term a b) (q : Term c d) (r : a ≡ c) (s : b ≡ d)
      → (∀ X → Fill (evalFrame (objectFrame p q r s X)))
      → Square (embed p) (embed q) r s
    pastingSquare p q r s flat =
      PseudonatTrans□ {C = HGpd} {HGpd} {F = F} {G} {p = embed p} {q = embed q} {r} {s}
        (funExtSquare λ X → transport (λ i → Square
          (cong-embed (at X) p (~ i)) (cong-embed (at X) q (~ i))
          (cong (at X) r) (cong (at X) s)) (flat X))
-- END VIBE
