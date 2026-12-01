(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75iq. *)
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
               Grind43s Grind43g148.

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

Lemma CASCADE75iq : forall w,
  hsteps (HB [1029848; 146199; 93098; 11637; 1633; 231; 75; 41; 14; 5] 1646830 1 1218119 (repeat (1, 2) 5196212 ++ (122250659, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [1029848; 146199; 93098; 11637; 1633; 231; 75; 41; 14; 5] 6843042 1 11610543 ((122250659, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75riq1.
  rewrite S75riq2.
  (* step 7277: M pop12 (5196212,) *)
  apply (pop12 5196212 [1029848; 146199; 93098; 11637; 1633; 231; 75; 41; 14; 5] 1646830 1218119 ((122250659, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75riq3.
Qed.

(* CASCADE75ir: steps 7278-7291 of the CASCADE75 chain. *)
