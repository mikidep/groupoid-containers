-- BEGIN VIBE
open import Cubical.LU2C.Base using (_[_,_]; module Not2C)
open import Cubical.WildCat.Instances.Types using (TypeCat)
open import Cubical.WildCat.FullSub using (⟨_⟩)
-- END VIBE
open import Cubical.Foundations.Prelude

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Triangle (ℓ : Level) where

open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

open import Cubical.WildCat.Base using (WildCat)
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Product
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.AsLU2C.Instances

open import Cubical.LU2C.Pseudofunctor.NatTrans.Path using (PseudonatTrans≡)
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ

open import Cubical.WildCat.Instances.GpdEndo ℓ
import Cubical.WildCat.AsLU2C.Notation GpdEndoWildCat as Endo
open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Coherence ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure ℓ
open import Cubical.WildCat.Monoidal.Definition.Endpoints MonoidalStrGpdEndo
import Cubical.WildCat.Monoidal.Instances.GpdEndo.LUnit ℓ as LUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit ℓ as RUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ as Assoc
-- END VIBE

open import Prelude.ExtraGpdLaws
open import Reflection.Reassoc

open WildNatTrans
open WildFunctor
-- BEGIN VIBE
open NotWC (TypeCat ℓ)
private
  -- TODO: check vibe
  triangle-ob-pasting : ∀ {ℓ} {A : Type ℓ} {a b c : A}
    (p : b ≡ a) (q : b ≡ c) →
    refl ∙ (sym p ∙ refl ∙ q) ∙ refl
    ≡ (sym (refl ∙ p) ∙ refl ∙ refl ∙ q) ∙ refl
  triangle-ob-pasting p q =
      refl ∙ (sym p ∙ refl ∙ q) ∙ refl
    ≡⟨ reassoc! ⟩
      (sym p ∙ refl ∙ q) ∙ refl
    ≡⟨ ∙r ∙r cong sym (lUnit p) ∙ ∙r ∙l ∙l lUnit q ⟩
      (sym (refl ∙ p) ∙ refl ∙ refl ∙ q) ∙ refl
    ∎

  -- TODO: check vibe
  triangle-hom-pasting : {A B C : Type ℓ}
    {a : A → A} {b : B → B} {c : C → C}
    {f : A → B} {g : B → C}
    (p : f ≡ f ⋆ b) (q : f ≡ a ⋆ f)
    (t : b ≡ b ⋆ b) (u : b ⋆ g ≡ g ⋆ c)
    (e : b ≡ id) (unit : f ◃ e ≡ sym p) →
    refl ∙ (sym p ▹ g ▹ c) ∙ refl
      ∙ (sym (p ▹ g ∙ f ◃ u) ∙ refl ∙ refl ∙ (q ▹ g ∙ refl))
      ∙ refl
    ≡ sym ((refl ∙ p) ▹ (b ⋆ g) ∙ f ◃ ((sym t ∙ refl ∙ t) ▹ g ∙ b ◃ u))
      ∙ refl ∙ f ◃ e ▹ g ∙ ((refl ∙ q) ▹ g ∙ refl)
  triangle-hom-pasting {a = a} {b} {c} {f} {g} p q t u e unit =
      refl ∙ (sym p ▹ g ▹ c) ∙ refl
        ∙ (sym (p ▹ g ∙ f ◃ u) ∙ refl ∙ refl ∙ (q ▹ g ∙ refl))
        ∙ refl
    ≡⟨ reassoc! ⟩
      (sym p ▹ (g ⋆ c) ∙ sym (p ▹ g ∙ f ◃ u)) ∙ q ▹ g
    ≡⟨ ∙r middle ⟩
      (sym (p ▹ (b ⋆ g) ∙ f ◃ b ◃ u) ∙ f ◃ e ▹ g) ∙ q ▹ g
    ≡⟨ reassoc! ⟩
      sym (p ▹ (b ⋆ g) ∙ f ◃ b ◃ u)
        ∙ refl ∙ f ◃ e ▹ g ∙ (q ▹ g ∙ refl)
    ≡⟨ ∙r cong (λ u′ → sym (p ▹ (b ⋆ g) ∙ f ◃ u′)) (lUnit (b ◃ u)) ⟩
      sym (p ▹ (b ⋆ g) ∙ f ◃ (refl ▹ g ∙ b ◃ u))
        ∙ refl ∙ f ◃ e ▹ g ∙ (q ▹ g ∙ refl)
    ≡⟨ ∙r cong (λ t′ → sym (t′ ▹ (b ⋆ g) ∙ f ◃ (refl ▹ g ∙ b ◃ u))) (lUnit p)
       ∙ ∙l ∙l ∙l ∙r cong (_▹ g) (lUnit q) ⟩
      sym ((refl ∙ p) ▹ (b ⋆ g) ∙ f ◃ (refl ▹ g ∙ b ◃ u))
        ∙ refl ∙ f ◃ e ▹ g ∙ ((refl ∙ q) ▹ g ∙ refl)
    ≡⟨ ∙r cong (λ t′ → sym ((refl ∙ p) ▹ (b ⋆ g) ∙ f ◃ (t′ ▹ g ∙ b ◃ u)))
         (sym (lCancel t) ∙ ∙l lUnit t) ⟩
      sym ((refl ∙ p) ▹ (b ⋆ g) ∙ f ◃ ((sym t ∙ refl ∙ t) ▹ g ∙ b ◃ u))
        ∙ refl ∙ f ◃ e ▹ g ∙ ((refl ∙ q) ▹ g ∙ refl)
    ∎
    where
    -- TODO: check vibe
    middle : sym p ▹ (g ⋆ c) ∙ sym (p ▹ g ∙ f ◃ u)
      ≡ sym (p ▹ (b ⋆ g) ∙ f ◃ b ◃ u) ∙ f ◃ e ▹ g
    middle =
        sym p ▹ (g ⋆ c) ∙ sym (p ▹ g ∙ f ◃ u)
      ≡⟨ ∙l symDistr (p ▹ g) (f ◃ u) ⟩
        sym p ▹ (g ⋆ c) ∙ sym (f ◃ u) ∙ sym p ▹ g
      ≡⟨ assoc-inf ∙ ∙r sym (symDistr (f ◃ u) (p ▹ (g ⋆ c))) ⟩
        sym (f ◃ u ∙ p ▹ (g ⋆ c)) ∙ sym p ▹ g
      ≡⟨ ∙r cong sym (whisk-interchange p u) ∙ ∙l cong (_▹ g) (sym unit) ⟩
        sym (p ▹ (b ⋆ g) ∙ f ◃ b ◃ u) ∙ f ◃ e ▹ g
      ∎

  module _ (F G : GpdEndo) where
    private
      module F = GpdEndo F
      module G = GpdEndo G
      open F using (F₁)
      open G using () renaming (F₁ to G₁)
      source = ⊗triangleₗₗ .F-ob (F , G)
      target = compWild .F-ob (F , G)
      left = ⊗triangleₗ .N-ob (F , G)
      right = ⊗triangleᵣ .N-ob (F , G)
      module L = GpdEndoTrans left
      module R = GpdEndoTrans right

    opaque
      unfolding compWild _⨾₁_ Id
        Assoc.⊗assoc Assoc.⊗assoc-ob RUnit.⊗rUnit RUnit.⊗rUnit-ob
        LUnit.⊗lUnit LUnit.⊗lUnit-ob
      -- TODO: check vibe
      component : L.N-ob ≡ R.N-ob
      component i X x = G₁ (id {x = ⟨ F.F₀ X ⟩}) x

      -- TODO: check vibe
      naturality : ∀ {x y} (f : HGpd [ x , y ]) →
        PathP (λ i →
          GpdEndo.F₁ source f ⋆ component i y ≡ component i x ⋆ GpdEndo.F₁ target f)
          (L.N-hom f) (R.N-hom f)
      naturality {x} {y} f i j z =
        triangle-ob-pasting (G.F-seq (F₁ f) id) (G.F-seq id (F₁ f)) i j z

    opaque
      -- TODO: check vibe
      triangle-ob : left ≡ right
      triangle-ob =
        componentPath {F = source} {G = target} {α = left} {β = right}
          component λ {x} {y} f → naturality {x} {y} f

  module _ {F F′ G G′ : GpdEndo} (α : GpdEndoTrans F F′) (β : GpdEndoTrans G G′) where
    private
      module F = GpdEndo F
      module F′ = GpdEndo F′
      module G = GpdEndo G
      module G′ = GpdEndo G′
      module α = GpdEndoTrans α
      module β = GpdEndoTrans β
      f = ⊗triangleₗₗ .F-hom (α , β)
      g = compWild .F-hom (α , β)
      r = f Endo.◃ triangle-ob F′ G′
      s = triangle-ob F G Endo.▹ g
      S = ⊗triangleₗₗ .F-ob (F , G)
      T = compWild .F-ob (F′ , G′)
      src = ⊗triangleₗ-pasting {F , G} {F′ , G′} (α , β)
      tgt = ⊗triangleᵣ-pasting {F , G} {F′ , G′} (α , β)
      actual : hGpd → PastingFrame
      actual = objectFrame {F = S} {G = T} src tgt r s

    opaque
      unfolding compWild _⨾₁_ Id
        Assoc.⊗assoc Assoc.⊗assoc-ob Assoc.⊗assoc-hom
        RUnit.⊗rUnit RUnit.⊗rUnit-ob RUnit.⊗rUnit-hom
        LUnit.⊗lUnit LUnit.⊗lUnit-ob LUnit.⊗lUnit-hom
        gpdEndo-id-left gpdEndo-id-right gpdEndo-associative-raw
        PseudonatTrans≡ componentPath triangle-ob component
      -- Check each edge after evaluating it at X and x. Projecting the
      -- already-pasted path would make conversion inspect its transports.
      -- TODO: check vibe
      flat-pasting : ∀ X → Fill (evalFrame (actual X))
      flat-pasting X i j x =
        triangle-hom-pasting
          {a = G.F₁ (id {x = ⟨ F.F₀ X ⟩})} {b = G.F₁ (id {x = ⟨ F′.F₀ X ⟩})}
          {c = G′.F₁ (id {x = ⟨ F′.F₀ X ⟩})}
          {f = G.F₁ {x = F.F₀ X} {y = F′.F₀ X} (α.N-ob X)}
          {g = β.N-ob (F′.F₀ X)}
          (G.F-seq (α.N-ob X) id) (G.F-seq id (α.N-ob X))
          (G.F-seq {x = F′.F₀ X} id id)
          (β.N-hom (id {x = ⟨ F′.F₀ X ⟩})) G.F-id (G.F-IdR (α.N-ob X))
          i j x

    -- TODO: check vibe
    triangle-hom : Square (⊗triangleₗ .N-hom (α , β)) (⊗triangleᵣ .N-hom (α , β)) r s
    triangle-hom = pastingSquare {F = S} {G = T} src tgt r s flat-pasting

-- TODO: check vibe
triangle : ⊗triangleₗ ≡ ⊗triangleᵣ
triangle = makeNatTransPath (funExt λ (F , G) → triangle-ob F G)
  λ (α , β) → triangle-hom α β
-- END VIBE
