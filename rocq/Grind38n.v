(* ================================================================= *)
(* Phase 70 (tail): the r24 = 4 closing (TOP70_4). *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind38a Grind38ab Grind38h.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma TOP70_4 : forall beta, 2 <= beta ->
  hsteps (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 1 224257712447
            ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
            (beta + 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
    149972557538 224257712446 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70h.
    apply (sTUP [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 224257712447
           4 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S70h0 | lia]. }
  apply (hsteps_trans _ (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
    149972557537 1 224257712446 ((2, 2) :: (2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70a. rewrite NUM70b.
    apply (hGRIND_even 112128856221 [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
           149972557537 ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S70g1 | exact S70g2]. }
  apply (hsteps_trans _ (HB [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70i'. rewrite NUM70j'. rewrite NUM70b.
    apply (hsteps_step _ (HB [S (S 224257712445); S 149972557537; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1));
      [apply hTRANS2_2; closearith | apply hsteps_refl]. }
  replace (beta + 2) with (3 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [224257712447; 149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 3 beta); lia.
Qed.

Print Assumptions TOP70_4.
