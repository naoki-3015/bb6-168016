(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75j. *)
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
               Grind43s Grind43g4.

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

Lemma CASCADE75j : forall w,
  hsteps (HB [494421; 67940; 11755; 7045; 1179; 678; 111; 20; 0] 871826 1 1043823 (repeat (1, 2) 3241267 ++ (11078871, 2) :: (1, 1) :: repeat (1, 2) 143429394 ++ (683346295, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [494421; 67940; 11755; 7045; 1179; 678; 111; 20; 0] 4113093 1 7526357 ((11078871, 2) :: (1, 1) :: repeat (1, 2) 143429394 ++ (683346295, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75rj1.
  rewrite S75rj2.
  (* step 240: M pop12 (3241267,) *)
  apply (pop12 3241267 [494421; 67940; 11755; 7045; 1179; 678; 111; 20; 0] 871826 1043823 ((11078871, 2) :: (1, 1) :: repeat (1, 2) 143429394 ++ (683346295, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75rj3.
Qed.

(* CASCADE75k: steps 241-246 of the CASCADE75 chain. *)
