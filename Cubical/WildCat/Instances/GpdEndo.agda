open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.WildCat.Functor using (WildFunctor; WildNatTrans)
open import Cubical.WildCat.NaturalTransformation.Base using (makeNatTransPath)

open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base


open import Cubical.WildCat.Base


open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path

open import Cubical.LU2C.Instances.Groupoids ℓ-zero

open import Reflection.Reassoc

module Cubical.WildCat.Instances.GpdEndo where


open import Cubical.WildCat.AsLU2C.Instances
open NotHGpd
-- BEGIN VIBE
-- TODO: check vibe
assoc-pasting : ∀ {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : Type}
  {top : a₀ → a₁} {middle₁ : b₀ → b₁} {middle₂ : c₀ → c₁} {bottom : d₀ → d₁}
  (upper₀ : a₀ → b₀) (lower₀ : b₀ → c₀) (last₁ : c₁ → d₁)
  {upper₁ : a₁ → b₁} {lower₁ : b₁ → c₁} {last₀ : c₀ → d₀}
  (upper-square : top ⋆ upper₁ ≡ upper₀ ⋆ middle₁)
  (lower-square : middle₁ ⋆ lower₁ ≡ lower₀ ⋆ middle₂)
  (last-square : middle₂ ⋆ last₁ ≡ last₀ ⋆ bottom)
  → (upper-square ▹ (lower₁ ⋆ last₁)
      ∙ upper₀ ◃ (lower-square ▹ last₁ ∙ lower₀ ◃ last-square))
    ≡ (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square) ▹ last₁
      ∙ (upper₀ ⋆ lower₀) ◃ last-square
assoc-pasting upper₀ lower₀ last₁ upper-square lower-square last-square = reassoc!

-- END VIBE
-- BEGIN VIBE
opaque
  unfolding unfoldET foldET unfoldT
  -- TODO: check vibe
  gpdEndo-id-left : {F G : GpdEndo} (α : GpdEndoTrans F G)
    → compGpdEndoTrans (idGpdEndoTrans F) α ≡ α
  gpdEndo-id-left {F} {G} α =
    PseudonatTrans≡ 
      {α = compGpdEndoTrans (idGpdEndoTrans F) α} {β = α}
      refl λ {x} {y} f → sym (lUnit _)

  -- TODO: check vibe
  gpdEndo-id-right : {F G : GpdEndo} (α : GpdEndoTrans F G)
    → compGpdEndoTrans α (idGpdEndoTrans G) ≡ α
  gpdEndo-id-right {F} {G} α =
    PseudonatTrans≡ 
      {α = compGpdEndoTrans α (idGpdEndoTrans G)} {β = α}
      refl λ {x} {y} f → sym (rUnit _)

module _ {F G H K : GpdEndo} (α : GpdEndoTrans F G) (β : GpdEndoTrans G H)
  (γ : GpdEndoTrans H K) where
  private
    module F = GpdEndo F
    module G = GpdEndo G
    module H = GpdEndo H
    module K = GpdEndo K
    open F using () renaming (F₁ to F₁)
    open G using () renaming (F₁ to G₁)
    open H using () renaming (F₁ to H₁)
    open K using () renaming (F₁ to K₁)
    module α = GpdEndoTrans α
    module β = GpdEndoTrans β
    module γ = GpdEndoTrans γ
    open α using () renaming (N-ob to α₀; N-hom to α□)
    open β using () renaming (N-ob to β₀; N-hom to β□)
    open γ using () renaming (N-ob to γ₀; N-hom to γ□)

    -- TODO: check vibe
    lhs rhs : GpdEndoTrans F K
    lhs = compGpdEndoTrans (compGpdEndoTrans α β) γ
    rhs = compGpdEndoTrans α (compGpdEndoTrans β γ)

    -- TODO: check vibe
    hom : {x y : WildCat.ob HGpdWC} (f : HGpdWC [ x , y ])
      → (α□ f ▹ β₀ y ∙ α₀ x ◃ β□  f) ▹ γ₀ y
        ∙ (α₀ x ⋆ β₀ x) ◃ γ□ f
      ≡ α□ f ▹ (β₀ y ⋆ γ₀ y)
        ∙ α₀ x ◃ (β□ f ▹ γ₀ y ∙ β₀ x ◃ γ□ f)
    hom {x} {y} f = sym (assoc-pasting
      {top     = F₁ f}
      {middle₁ = G₁ f}
      {middle₂ = H₁ f}
      {bottom  = K₁ f}
      (α₀ x) (β₀ x) (γ₀ y) {α₀ y} {β₀ y} {γ₀ x}
      (α□ f) (β□ f) (γ□ f))

  opaque
    unfolding unfoldET foldET unfoldT
    -- TODO: check vibe
    gpdEndo-associative-raw :
      GpdEndoTrans.str lhs ≡ GpdEndoTrans.str rhs
    gpdEndo-associative-raw =
      makeNatTransPath refl hom

    -- TODO: check vibe
    gpdEndo-associative : lhs ≡ rhs
    gpdEndo-associative =
      PseudonatTrans≡ 
        (cong WildNatTrans.N-ob gpdEndo-associative-raw)
        λ f i → WildNatTrans.N-hom (gpdEndo-associative-raw i) f

GpdEndoWildCat : WildCat (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
GpdEndoWildCat = record where
  ob = GpdEndo
  Hom[_,_] = GpdEndoTrans
  id {x = F} = idGpdEndoTrans F
  _⋆_ = compGpdEndoTrans
  ⋆IdL = gpdEndo-id-left
  ⋆IdR = gpdEndo-id-right
  ⋆Assoc = gpdEndo-associative
-- END VIBE
