open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

open import Cubical.WildCat.Base hiding (_[_,_])
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Functor.Instances.GpdEndoComp using (compWild)

module Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc
  (ℓ : Level) where

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Cubical.WildCat.Instances.GpdEndo
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.Constructions ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero

open import Cubical.WildCat.AsLU2C.Instances
open import Prelude.Reassoc
open import Reflection.Reassoc
open import Prelude.ExtraGpdLaws
-- BEGIN VIBE
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc.Pasting
  using (module Pasting; map-comparison; whisker-pasting)
-- END VIBE

open NotHGpd
open NotWC GpdEndoWildCat

module _ (F G H : GpdEndo) where
  open WildNatTrans
  open IsGpdEndoTrans
  open GpdEndoTransConv

  ⊗assoc-ob : GpdEndoTrans (F ⨾₀ (G ⨾₀ H)) ((F ⨾₀ G) ⨾₀ H)
  ⊗assoc-ob .fst .N-ob X = idfun _
  ⊗assoc-ob .fst .N-hom f = refl
  ⊗assoc-ob .snd =
    fromStrict {F = F ⨾₀ (G ⨾₀ H)} {(F ⨾₀ G) ⨾₀ H} strictGoal
    where
    strictGoal : _
    strictGoal .N-hom-id {x} = reassoc!
    strictGoal .N-hom-seq f g = reassoc!

module _ {F G H F′ G′ H′ : GpdEndo}
  (α : GpdEndoTrans F F′)
  (β : GpdEndoTrans G G′)
  (γ : GpdEndoTrans H H′) where

  private asc₀ = ⊗assoc-ob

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
  open GpdEndoTrans {F = F} {F′} α using ()
    renaming (N-ob to α₀; N-hom to α□)
  open GpdEndoTrans {F = G} {G′} β using ()
    renaming (N-ob to β₀; N-hom to β□)
  open GpdEndoTrans {F = H} {H′} γ using ()
    renaming (N-ob to γ₀; N-hom to γ□)

  -- Naturality in all three arguments; ";" means left-to-right composition.
  --
  --   F ; (G ; H) ---- alpha ; (beta ; gamma) ----> F' ; (G' ; H')
  --       |                                               |
  --       | assoc(F,G,H)                                  | assoc(F',G',H')
  --       v                                               v
  --   (F ; G) ; H ---- (alpha ; beta) ; gamma ----> (F' ; G') ; H'
  --
  -- Both vertical arrows have identity components. At x, the two routes
  -- are compared by the inverse of H's composition comparison:
  --
  --   H(G(alpha_x)) ; H(beta_F'x) ; gamma_G'F'x
  --                         |
  --                         | H.F-seq^{-1}, whiskered by gamma_G'F'x
  --                         v
  --   H(G(alpha_x) ; beta_F'x) ; gamma_G'F'x

  ⊗assoc-hom :
    _⋆_ {x = F ⨾₀ (G ⨾₀ H)} {F′ ⨾₀ (G′ ⨾₀ H′)} {(F′ ⨾₀ G′) ⨾₀ H′}
      (_⨾₁_ {F = F} {F′} {G ⨾₀ H} {G′ ⨾₀ H′}
        α (_⨾₁_ {F = G} {G′} {H} {H′} β γ))
      (asc₀ F′ G′ H′)
    ≡ _⋆_ {x = F ⨾₀ (G ⨾₀ H)} {(F ⨾₀ G) ⨾₀ H} {(F′ ⨾₀ G′) ⨾₀ H′}
      (asc₀ F G H)
      (_⨾₁_ {F = F ⨾₀ G} {F′ ⨾₀ G′} {H} {H′}
        (_⨾₁_ {F = F} {F′} {G} {G′} α β) γ)
  -- BEGIN VIBE
  -- TODO: check vibe
  ⊗assoc-hom =
    GpdEndoTrans≡ {F = F ⨾₀ (G ⨾₀ H)} {G = (F′ ⨾₀ G′) ⨾₀ H′}
      (funExt component) λ {x} {y} f → compPath→Square (naturality {x} {y} f)
    where
    source = _⨾₁_ {F = F} {F′} {G ⨾₀ H} {G′ ⨾₀ H′}
      α (_⨾₁_ {F = G} {G′} {H} {H′} β γ)
    target = _⨾₁_ {F = F ⨾₀ G} {F′ ⨾₀ G′} {H} {H′}
      (_⨾₁_ {F = F} {F′} {G} {G′} α β) γ
    module source = GpdEndoTrans {F = F ⨾₀ (G ⨾₀ H)} {F′ ⨾₀ (G′ ⨾₀ H′)} source
    module target = GpdEndoTrans {F = (F ⨾₀ G) ⨾₀ H} {(F′ ⨾₀ G′) ⨾₀ H′} target

    -- TODO: check vibe
    component : ∀ x → source.N-ob x ≡ target.N-ob x
    component x = sym (H.F-seq (G₁ (α₀ x)) (β₀ (F′₀ x))) ▹ γ₀ (G′₀ (F′₀ x))

    module _ {x y : LU2C.ob HGpd} (f : HGpd [ x , y ]) where
      private
        module Paste = Pasting H
          {a₀ = G₀ (F₀ x)} {b₀ = G₀ (F′₀ x)} {c₀ = G′₀ (F′₀ x)}
          {a₁ = G₀ (F₀ y)} {b₁ = G₀ (F′₀ y)} {c₁ = G′₀ (F′₀ y)}
          (G₁ (F₁ f)) (G₁ (F′₁ f)) (G′₁ (F′₁ f))
          (G₁ (α₀ x)) (β₀ (F′₀ x)) (G₁ (α₀ y)) (β₀ (F′₀ y))
          (G.F□ {x = F₀ x} {F₀ y} {F′₀ y} {F′₀ x}
            {f = F₁ f} {α₀ y} {α₀ x} {F′₁ f} (α□ f))
          (β□ (F′₁ f))

        -- TODO: check vibe
        source-normal =
          (Paste.upper-image ▹ H₁ (β₀ (F′₀ y))
            ∙ H₁ (G₁ (α₀ x)) ◃ Paste.lower-image) ▹ γ₀ (G′₀ (F′₀ y))
          ∙ (H₁ (G₁ (α₀ x)) ⋆ H₁ (β₀ (F′₀ x))) ◃ γ□ (G′₁ (F′₁ f))
        -- TODO: check vibe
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

      -- TODO: check vibe
      naturality : _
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

module _ (F G H : GpdEndo) where
  open WildNatTrans
  open IsGpdEndoTrans
  open GpdEndoTransConv
  open wildIsIso

  ⊗assoc-isIs : wildIsIso {C = GpdEndoWildCat}
    {x = F ⨾₀ (G ⨾₀ H)} {y = (F ⨾₀ G) ⨾₀ H} (⊗assoc-ob F G H)
  ⊗assoc-isIs .inv' .fst .N-ob _ = idfun _
  ⊗assoc-isIs .inv' .fst .N-hom _ = refl
  ⊗assoc-isIs .inv' .snd =
    fromStrict {F = (F ⨾₀ G) ⨾₀ H} {F ⨾₀ (G ⨾₀ H)} strictGoal
    where
    strictGoal : _
    strictGoal .N-hom-id {x} = reassoc!
    strictGoal .N-hom-seq f g = reassoc!
  ⊗assoc-isIs .sect =
    GpdEndoTrans≡ {F = (F ⨾₀ G) ⨾₀ H} {G = (F ⨾₀ G) ⨾₀ H}
      refl λ f → reassoc!
  ⊗assoc-isIs .retr =
    GpdEndoTrans≡ {F = F ⨾₀ (G ⨾₀ H)} {G = F ⨾₀ (G ⨾₀ H)}
      refl λ f → reassoc!

⊗assoc : WildNatIso _ GpdEndoWildCat (assocₗ compWild) (assocᵣ compWild)
⊗assoc = record where
  trans = record where
    N-ob (F , G , H) = ⊗assoc-ob F G H
    N-hom {F , G , H} {F′ , G′ , H′} (α , β , γ) =
      ⊗assoc-hom {F} {G} {H} {F′} {G′} {H′} α β γ
  isIs (F , G , H) = ⊗assoc-isIs F G H
