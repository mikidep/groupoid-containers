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
import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero as NC
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path

open import Cubical.LU2C.Instances.Groupoids ℓ-zero

open import Reflection.Reassoc

open LU2C HGpd using () renaming (str to ⟨HGpd⟩)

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
  unfolding GpdEndoTrans.parts GpdEndo.str mkEndoTrans transParts mkPseudonatTrans NC.idPseudonatTrans NC.compPseudonatTrans
  -- TODO: check vibe
  gpdEndo-id-left : {F G : GpdEndo} (α : GpdEndoTrans F G) →
    NC.compPseudonatTrans {F} {F} {G} (NC.idPseudonatTrans F) α ≡ α
  gpdEndo-id-left {F} {G} α = GpdEndoTrans≡ {F = F} {G} {α = NC.compPseudonatTrans {F} {F} {G} (NC.idPseudonatTrans F) α} {β = α} refl λ f → sym (lUnit (GpdEndoTrans.N-hom {F = F} {G} α f))
  -- TODO: check vibe
  gpdEndo-id-right : {F G : GpdEndo} (α : GpdEndoTrans F G) →
    NC.compPseudonatTrans {F} {G} {G} α (NC.idPseudonatTrans G) ≡ α
  gpdEndo-id-right {F} {G} α = GpdEndoTrans≡ {F = F} {G} {α = NC.compPseudonatTrans {F} {G} {G} α (NC.idPseudonatTrans G)} {β = α} refl λ f → sym (rUnit (GpdEndoTrans.N-hom {F = F} {G} α f))
  -- TODO: check vibe
  gpdEndo-associative-raw : {F G H K : GpdEndo} (α : GpdEndoTrans F G) (β : GpdEndoTrans G H)
    (γ : GpdEndoTrans H K) → GpdEndoTrans.str {F = F} {K} (NC.compPseudonatTrans {F} {H} {K} (NC.compPseudonatTrans {F} {G} {H} α β) γ)
    ≡ GpdEndoTrans.str {F = F} {K} (NC.compPseudonatTrans {F} {G} {K} α (NC.compPseudonatTrans {G} {H} {K} β γ))
  gpdEndo-associative-raw {F} {G} {H} {K} α β γ = rawPath
    where
    module F = GpdEndo F
    module G = GpdEndo G
    module H = GpdEndo H
    module K = GpdEndo K
    module α = GpdEndoTrans {F = F} {G} α
    module β = GpdEndoTrans {F = G} {H} β
    module γ = GpdEndoTrans {F = H} {K} γ
    open α using () renaming (N-ob to α₀; N-hom to α□)
    open β using () renaming (N-ob to β₀; N-hom to β□)
    open γ using () renaming (N-ob to γ₀; N-hom to γ□)

    -- TODO: check vibe
    lhs rhs : GpdEndoTrans F K
    lhs = NC.compPseudonatTrans {F} {H} {K} (NC.compPseudonatTrans {F} {G} {H} α β) γ
    rhs = NC.compPseudonatTrans {F} {G} {K} α (NC.compPseudonatTrans {G} {H} {K} β γ)

    module lhs = GpdEndoTrans {F = F} {K} lhs
    module rhs = GpdEndoTrans {F = F} {K} rhs

    -- TODO: check vibe
    hom : {x y : WildCat.ob HGpdRaw} (f : HGpdRaw [ x , y ])
      → (α□ {x} {y} f ▹ β₀ y ∙ α₀ x ◃ β□ {x} {y} f) ▹ γ₀ y
        ∙ (α₀ x ⋆ β₀ x) ◃ γ□ {x} {y} f
      ≡ α□ {x} {y} f ▹ (β₀ y ⋆ γ₀ y)
        ∙ α₀ x ◃ (β□ {x} {y} f ▹ γ₀ y ∙ β₀ x ◃ γ□ {x} {y} f)
    hom {x} {y} f = sym (assoc-pasting
      {top = WildFunctor.F-hom F.str {x} {y} f}
      {middle₁ = WildFunctor.F-hom G.str {x} {y} f}
      {middle₂ = WildFunctor.F-hom H.str {x} {y} f}
      {bottom = WildFunctor.F-hom K.str {x} {y} f}
      (α₀ x) (β₀ x) (γ₀ y) {α₀ y} {β₀ y} {γ₀ x}
      (α□ {x} {y} f) (β□ {x} {y} f) (γ□ {x} {y} f))

    -- TODO: check vibe
    rawPath : lhs.str ≡ rhs.str
    rawPath = makeNatTransPath {α = lhs.str} {β = rhs.str} refl
      λ {x} {y} f → hom {x} {y} f

-- TODO: check vibe
gpdEndo-associative : {F G H K : GpdEndo} (α : GpdEndoTrans F G) (β : GpdEndoTrans G H)
  (γ : GpdEndoTrans H K) → NC.compPseudonatTrans {F} {H} {K} (NC.compPseudonatTrans {F} {G} {H} α β) γ
  ≡ NC.compPseudonatTrans {F} {G} {K} α (NC.compPseudonatTrans {G} {H} {K} β γ)
gpdEndo-associative {F} {G} {H} {K} α β γ =
  endoTransPath {F = F} {K}
    {α = NC.compPseudonatTrans {F} {H} {K} (NC.compPseudonatTrans {F} {G} {H} α β) γ}
    {β = NC.compPseudonatTrans {F} {G} {K} α (NC.compPseudonatTrans {G} {H} {K} β γ)}
    (gpdEndo-associative-raw {F} {G} {H} {K} α β γ)

GpdEndoWildCat : WildCat (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
GpdEndoWildCat = record where
  ob = GpdEndo
  Hom[_,_] = GpdEndoTrans
  id {x = F} = NC.idPseudonatTrans F
  _⋆_ = NC.compPseudonatTrans
  ⋆IdL = gpdEndo-id-left
  ⋆IdR = gpdEndo-id-right
  ⋆Assoc = gpdEndo-associative
-- END VIBE
