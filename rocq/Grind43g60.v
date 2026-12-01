(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75cw. *)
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
               Grind43s Grind43g59.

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

Lemma CASCADE75cw : forall w,
  hsteps (HB [312397063; 89086053; 45267582; 4341416; 1411559; 846079; 132251; 86512; 16539; 2817; 1428; 431; 266; 48; 5] 595875326 1 87470968 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [312397063; 89086053; 45267582; 4341416; 1411559; 846079; 132251; 86512; 16539; 2817; 1428; 431; 266; 48; 5] 595875327 1 87470970 ((1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75rcw1.
  rewrite S75rcw2.
  (* step 2875: M pop12 (1,) *)
  apply (pop12 1 [312397063; 89086053; 45267582; 4341416; 1411559; 846079; 132251; 86512; 16539; 2817; 1428; 431; 266; 48; 5] 595875326 87470968 ((1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75rcw3.
Qed.

(* CASCADE75cx: steps 2876-2876 of the CASCADE75 chain. *)
