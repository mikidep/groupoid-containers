open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc
  (ℓ : Level) where

open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ using (compWild)

open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.WildCat.Instances.GpdEndo ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ

open import Cubical.WildCat.AsLU2C.Instances
open import Reflection.Reassoc
open import Prelude.ExtraGpdLaws
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc.Pasting ℓ
  using (module Pasting; map-comparison; whisker-pasting)
-- END VIBE

open NotHGpd
open NotWC GpdEndoWildCat

-- BEGIN VIBE
module _ (F G H : GpdEndo) where
  opaque
    unfolding _⨾₀_ foldET
    -- TODO: check vibe
    ⊗assoc-ob : GpdEndoTrans (F ⨾₀ (G ⨾₀ H)) ((F ⨾₀ G) ⨾₀ H)
    ⊗assoc-ob = foldET parts
      where
      -- TODO: check vibe
      parts : GpdEndoTransΣ (F ⨾₀ (G ⨾₀ H)) ((F ⨾₀ G) ⨾₀ H)
      parts = record where
        fst = record where
          N-ob _ = idfun _
          N-hom _ = refl
        snd = record where
          N-hom-id {x} = reassoc!
          N-hom-seq f g = reassoc!

private asc₀ = ⊗assoc-ob
-- END VIBE

module _ {F G H F′ G′ H′ : GpdEndo}
  (α : GpdEndoTrans F F′)
  (β : GpdEndoTrans G G′)
  (γ : GpdEndoTrans H H′) where

  private
    module F = GpdEndo F
    module G = GpdEndo G
    module H = GpdEndo H
    module F′ = GpdEndo F′
    module G′ = GpdEndo G′
    module H′ = GpdEndo H′

  open F using (F₀; F₁)
  open G using () renaming (F₀ to G₀; F₁ to G₁; F₂ to G₂)
  open H using () renaming (F₁ to H₁; F₂ to H₂)
  open F′ using () renaming (F₀ to F′₀; F₁ to F′₁)
  open G′ using () renaming (F₀ to G′₀; F₁ to G′₁)
  open H′ using () renaming (F₁ to H′₁)
  open GpdEndoTrans α using ()
    renaming (N-ob to α₀; N-hom to α□)
  open GpdEndoTrans β using ()
    renaming (N-ob to β₀; N-hom to β□)
  open GpdEndoTrans γ using ()
    renaming (N-ob to γ₀; N-hom to γ□)

  -- BEGIN VIBE
  --                      α ⨾₁ (β ⨾₁ γ)
  --      F ⨾₀ (G ⨾₀ H) ────────────────→ F′ ⨾₀ (G′ ⨾₀ H′)
  --           │                                │
  -- asc₀ F G H│                                │asc₀ F′ G′ H′
  --           ↓                                ↓
  --      (F ⨾₀ G) ⨾₀ H ────────────────→ (F′ ⨾₀ G′) ⨾₀ H′
  --                      (α ⨾₁ β) ⨾₁ γ
  --
  -- At x, sym (H.F-seq _ _) compares the two ways of applying H to
  -- G₁ (α₀ x) ⋆ β₀ (F′₀ x); both are post-whiskered by γ₀ (G′₀ (F′₀ x)).
  opaque
    unfolding _⨾₁_ ⊗assoc-ob foldET
    -- TODO: check vibe
    ⊗assoc-hom : (α ⨾₁ (β ⨾₁ γ)) ⋆ asc₀ F′ G′ H′
      ≡ asc₀ F G H ⋆ ((α ⨾₁ β) ⨾₁ γ)
    ⊗assoc-hom = PseudonatTrans≡
      (funExt component) λ f → compPath→Square (naturality f)
      where
      module source = GpdEndoTrans (α ⨾₁ (β ⨾₁ γ))
      module target = GpdEndoTrans ((α ⨾₁ β) ⨾₁ γ)

      -- TODO: check vibe
      component : ∀ x → source.N-ob x ≡ target.N-ob x
      component x = sym (H.F-seq (G₁ (α₀ x)) (β₀ (F′₀ x))) ▹ γ₀ (G′₀ (F′₀ x))

      module _ {x y : hGpd} (f : HGpd[ x , y ]) where
        private
          module Paste = Pasting H
            {a₀ = G₀ (F₀ x)} {b₀ = G₀ (F′₀ x)} {c₀ = G′₀ (F′₀ x)}
            {a₁ = G₀ (F₀ y)} {b₁ = G₀ (F′₀ y)} {c₁ = G′₀ (F′₀ y)}
            (G₁ (F₁ f)) (G₁ (F′₁ f)) (G′₁ (F′₁ f))
            (G₁ (α₀ x)) (β₀ (F′₀ x)) (G₁ (α₀ y)) (β₀ (F′₀ y))
            (G.F□ {x = F₀ x} {F₀ y} {F′₀ y} {F′₀ x}
              {f = F₁ f} {α₀ y} {α₀ x} {F′₁ f} (α□ f))
            (β□ (F′₁ f))

          opaque
            unfolding component
            -- TODO: check vibe
            source-normal :
              H₁ (G₁ (F₁ f)) ⋆ source.N-ob y
              ≡ source.N-ob x ⋆ H′₁ (G′₁ (F′₁ f))
            source-normal =
              (Paste.upper-image ▹ H₁ (β₀ (F′₀ y))
                ∙ H₁ (G₁ (α₀ x)) ◃ Paste.lower-image) ▹ γ₀ (G′₀ (F′₀ y))
              ∙ (H₁ (G₁ (α₀ x)) ⋆ H₁ (β₀ (F′₀ x))) ◃ γ□ (G′₁ (F′₁ f))
            -- TODO: check vibe
            target-normal :
              H₁ (G₁ (F₁ f)) ⋆ target.N-ob y
              ≡ target.N-ob x ⋆ H′₁ (G′₁ (F′₁ f))
            target-normal =
              Paste.pasted-image ▹ γ₀ (G′₀ (F′₀ y))
              ∙ H₁ (G₁ (α₀ x) ⋆ β₀ (F′₀ x)) ◃ γ□ (G′₁ (F′₁ f))

            -- TODO: check vibe
            source-normalize : source.N-hom f ∙ refl ≡ source-normal
            source-normalize =
              source.N-hom f ∙ refl
                  ≡⟨ ∙r ∙r cong (_▹ (H₁ (β₀ (F′₀ y)) ⋆ γ₀ (G′₀ (F′₀ y))))
                    ( ∙r symDistr (H₂ (G.F-seq (F₁ f) (α₀ y)))
                        (H.F-seq (G₁ (F₁ f)) (G₁ (α₀ y)))
                    ∙ map-comparison (H₁ {x = G₀ (F₀ x) .fst} {G₀ (F′₀ y) .fst})
                        (sym (H.F-seq (G₁ (F₁ f)) (G₁ (α₀ y))))
                        (sym (G.F-seq (F₁ f) (α₀ y))) (G₂ (α□ f))
                        (G.F-seq (α₀ x) (F′₁ f))
                        (H.F-seq (G₁ (α₀ x)) (G₁ (F′₁ f)))
                    ) ⟩
              (Paste.upper-image ▹ (H₁ (β₀ (F′₀ y)) ⋆ γ₀ (G′₀ (F′₀ y)))
                ∙ H₁ (G₁ (α₀ x)) ◃
                  (Paste.lower-image ▹ γ₀ (G′₀ (F′₀ y))
                    ∙ H₁ (β₀ (F′₀ x)) ◃ γ□ (G′₁ (F′₁ f))))
              ∙ refl
                  ≡⟨ whisker-pasting
                    {top = H₁ (G₁ (F₁ f))} {bottom = H′₁ (G′₁ (F′₁ f))}
                    (H₁ (G₁ (α₀ x))) (H₁ (β₀ (F′₀ x))) (γ₀ (G′₀ (F′₀ y)))
                    {upper₁ = H₁ (G₁ (α₀ y))} {last₀ = γ₀ (G′₀ (F′₀ x))}
                    Paste.upper-image Paste.lower-image (γ□ (G′₁ (F′₁ f))) ⟩
              source-normal
                  ∎

            -- TODO: check vibe
            normalized-square : Square source-normal target-normal
              (H₁ (G₁ (F₁ f)) ◃ component y)
              (component x ▹ H′₁ (G′₁ (F′₁ f)))
            normalized-square i =
              Paste.square i ▹ γ₀ (G′₀ (F′₀ y))
              ∙ sym (H.F-seq (G₁ (α₀ x)) (β₀ (F′₀ x))) i ◃ γ□ (G′₁ (F′₁ f))

        opaque
          unfolding component source-normal target-normal
          -- TODO: check vibe
          naturality :
            H₁ (G₁ (F₁ f)) ◃ component y ∙ (refl ∙ target.N-hom f)
            ≡ (source.N-hom f ∙ refl) ∙ component x ▹ H′₁ (G′₁ (F′₁ f))
          naturality =
            H₁ (G₁ (F₁ f)) ◃ component y ∙ (refl ∙ target.N-hom f)
                ≡⟨ ∙l sym (lUnit target-normal) ⟩
            H₁ (G₁ (F₁ f)) ◃ component y ∙ target-normal
                ≡⟨ Square→compPath normalized-square ⟩
            source-normal ∙ component x ▹ H′₁ (G′₁ (F′₁ f))
                ≡⟨ ∙r sym source-normalize ⟩
            (source.N-hom f ∙ refl) ∙ component x ▹ H′₁ (G′₁ (F′₁ f))
                ∎
  -- END VIBE

-- BEGIN VIBE
module _ (F G H : GpdEndo) where
  opaque
    unfolding ⊗assoc-ob foldET
    -- TODO: check vibe
    ⊗assoc-inv : GpdEndoTrans ((F ⨾₀ G) ⨾₀ H) (F ⨾₀ (G ⨾₀ H))
    ⊗assoc-inv = foldET parts
      where
      -- TODO: check vibe
      parts : GpdEndoTransΣ ((F ⨾₀ G) ⨾₀ H) (F ⨾₀ (G ⨾₀ H))
      parts = record where
        fst = record where
          N-ob _ = idfun _
          N-hom _ = refl
        snd = record where
          N-hom-id {x} = reassoc!
          N-hom-seq f g = reassoc!

    -- TODO: check vibe
    ⊗assoc-isIs : wildIsIso {C = GpdEndoWildCat}
      {x = F ⨾₀ (G ⨾₀ H)} {(F ⨾₀ G) ⨾₀ H} (asc₀ F G H)
    ⊗assoc-isIs = record where
      inv' = ⊗assoc-inv
      sect = PseudonatTrans≡
        {α = compGpdEndoTrans ⊗assoc-inv (asc₀ F G H)}
        {β = idGpdEndoTrans ((F ⨾₀ G) ⨾₀ H)}
        refl λ _ → sym (lUnit refl)
      retr = PseudonatTrans≡
        {α = compGpdEndoTrans (asc₀ F G H) ⊗assoc-inv}
        {β = idGpdEndoTrans (F ⨾₀ (G ⨾₀ H))}
        refl λ _ → sym (lUnit refl)
-- END VIBE

-- BEGIN VIBE
opaque
  unfolding compWild
  -- TODO: check vibe
  ⊗assoc : WildNatIso _ GpdEndoWildCat (assocₗ compWild) (assocᵣ compWild)
  ⊗assoc = record where
    trans = record where
      N-ob (F , G , H) = asc₀ F G H
      N-hom (α , β , γ) = ⊗assoc-hom α β γ
    isIs (F , G , H) = ⊗assoc-isIs F G H
-- END VIBE
